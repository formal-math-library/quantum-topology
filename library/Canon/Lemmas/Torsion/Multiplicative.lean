/-
Multiplicativity of the torsion in short exact sequences of acyclic based chain complexes.
-/
import Canon.Lemmas.Torsion.Unique

/-!
# Multiplicativity of the torsion

Let `0 → C' → C → C'' → 0` be a short exact sequence of based chain complexes over a field that
vanish above degree `m`, with compatible bases: the basis `c_i` of `C_i` is equivalent to the basis
`c'_i` of `C'_i` followed by a lift of the basis `c''_i` of `C''_i`. If `C'` and `C` are acyclic,
then so is `C''`, and

`τ(C) = (-1)^ν τ(C') τ(C'')`, where `ν = ∑_{i=0}^{m} α_i(C'') α_{i-1}(C')` and
`α_i = ∑_{j ≤ i} dim C_j`

(Turaev, *A surgery formula for the torsions and Seiberg-Witten invariants of 3-manifolds*,
formula (2.2.c)).

* `Torsion.bracket_swap_blocks`: exchanging two adjacent blocks of `p` and `q` vectors multiplies
  a determinant by `(-1)^{pq}`.
* `Torsion.bracket_append_of_exact`, `Torsion.bracket_four_blocks_of_exact`: determinants in a
  short exact sequence of based vector spaces.
* `Torsion.isSplitting_append`: auxiliary choices for `C` from those of `C'` and `C''`.
* `Torsion.acyclic_of_exact`: the quotient `C''` is acyclic if `C'` and `C` are.
* `Torsion.torsion_eq_mul_of_exact`: the multiplicativity, for the empty bases of the homology.
-/

open CategoryTheory

namespace Torsion

universe u v

/-!
## Determinants of lists of vectors

The determinant `[v / c]` of a sequence `v` is the determinant of its list of vectors; in this
form sequences are juxtaposed by `++`.
-/

section ListDet

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V] {n : ℕ}

/-- The determinant of a sequence, as the determinant of its list of vectors. -/
theorem bracket_eq_bracket_ofFn (c : Module.Basis (Fin n) F V) {N : ℕ} (v : Fin N → V) :
    bracket c v = bracket c (List.ofFn v).get := by
  have key : ∀ (N' : ℕ) (hN : N' = N) (w : Fin N' → V), (∀ x, w x = v (Fin.cast hN x)) →
      bracket c w = bracket c v := by
    intro N' hN w hw
    subst hN
    exact congrArg _ (funext hw)
  exact (key _ List.length_ofFn _ fun x => by simp; rfl).symm

/-- Exchanging two adjacent vectors changes the sign of the determinant. -/
theorem bracket_swap_adjacent (c : Module.Basis (Fin n) F V) (L₁ L₂ : List V) (a b : V) :
    bracket c (L₁ ++ a :: b :: L₂).get = -bracket c (L₁ ++ b :: a :: L₂).get := by
  by_cases h : n = (L₁ ++ a :: b :: L₂).length
  · have h' : n = (L₁ ++ b :: a :: L₂).length := by simpa using h
    have hlen : n = L₁.length + (L₂.length + 2) := by simpa using h
    unfold bracket
    rw [dif_pos h, dif_pos h']
    let i₀ : Fin n := ⟨L₁.length, by omega⟩
    let i₁ : Fin n := ⟨L₁.length + 1, by omega⟩
    have hne : i₀ ≠ i₁ := by
      intro h01
      have := congrArg Fin.val h01
      simp [i₀, i₁] at this
    have key : (L₁ ++ a :: b :: L₂).get ∘ Fin.cast h =
        ((L₁ ++ b :: a :: L₂).get ∘ Fin.cast h') ∘ Equiv.swap i₀ i₁ := by
      funext k
      simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
      by_cases h0 : k = i₀
      · subst h0
        simp [i₀, i₁]
      · by_cases h1 : k = i₁
        · subst h1
          simp [i₀, i₁]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hk0 : (k : ℕ) ≠ L₁.length := fun hk => h0 (Fin.ext hk)
          have hk1 : (k : ℕ) ≠ L₁.length + 1 := fun hk => h1 (Fin.ext hk)
          simp only [List.getElem_append]
          split_ifs with hlt
          · rfl
          · obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) - L₁.length = j + 2 :=
              ⟨(k : ℕ) - L₁.length - 2, by omega⟩
            simp [hj]
    rw [key, AlternatingMap.map_swap _ _ hne]
  · have h' : ¬ n = (L₁ ++ b :: a :: L₂).length := by simpa using h
    unfold bracket
    rw [dif_neg h, dif_neg h', neg_zero]

/-- Moving a vector across a list of `M.length` vectors multiplies the determinant by
`(-1)^{M.length}`. -/
theorem bracket_move (c : Module.Basis (Fin n) F V) (L₁ M L₂ : List V) (a : V) :
    bracket c (L₁ ++ a :: (M ++ L₂)).get =
      (-1) ^ M.length * bracket c (L₁ ++ (M ++ a :: L₂)).get := by
  induction M generalizing L₁ with
  | nil => simp
  | cons x M ih =>
    have h1 : L₁ ++ a :: (x :: M ++ L₂) = L₁ ++ a :: x :: (M ++ L₂) := by simp
    have h2 : L₁ ++ x :: a :: (M ++ L₂) = (L₁ ++ [x]) ++ a :: (M ++ L₂) := by simp
    have h3 : (L₁ ++ [x]) ++ (M ++ a :: L₂) = L₁ ++ (x :: M ++ a :: L₂) := by simp
    rw [h1, bracket_swap_adjacent, h2, ih, h3, List.length_cons, pow_succ]
    ring

/-- Exchanging two adjacent blocks of `A.length` and `B.length` vectors multiplies the
determinant by `(-1)^{A.length * B.length}`. -/
theorem bracket_swap_blocks (c : Module.Basis (Fin n) F V) (L₁ A B L₂ : List V) :
    bracket c (L₁ ++ (A ++ (B ++ L₂))).get =
      (-1) ^ (A.length * B.length) * bracket c (L₁ ++ (B ++ (A ++ L₂))).get := by
  induction A generalizing L₁ with
  | nil => simp
  | cons x A ih =>
    have h1 : L₁ ++ (x :: A ++ (B ++ L₂)) = (L₁ ++ [x]) ++ (A ++ (B ++ L₂)) := by simp
    have h2 : (L₁ ++ [x]) ++ (B ++ (A ++ L₂)) = L₁ ++ x :: (B ++ (A ++ L₂)) := by simp
    have h3 : L₁ ++ (B ++ x :: (A ++ L₂)) = L₁ ++ (B ++ (x :: A ++ L₂)) := by simp
    rw [h1, ih, h2, bracket_move, h3, List.length_cons, Nat.add_mul, pow_add, one_mul]
    ring

end ListDet

/-!
## Determinants in a short exact sequence of based vector spaces
-/

section ExactDet

variable {F : Type u} [Field F] {V' V V'' : Type v} [AddCommGroup V'] [Module F V']
  [AddCommGroup V] [Module F V] [AddCommGroup V''] [Module F V'']

/-- The determinant of a sequence of the same length as the basis. -/
theorem bracket_of_length_eq {n : ℕ} (c : Module.Basis (Fin n) F V) (L : List V)
    (h : n = L.length) : bracket c L.get = c.det (L.get ∘ Fin.cast h) := by
  unfold bracket
  rw [dif_pos h]

/-- **Determinants in a short exact sequence.** Let `0 → V' → V → V'' → 0` be a short exact
sequence of vector spaces with bases `c'`, `c`, `c''` such that `c` is equivalent to `c'` followed
by a lift `e` of `c''`. For `n'` vectors of `V'` followed by vectors of `V`, the determinant in `V`
is the product of the determinants of the vectors of `V'` and of the images in `V''`. -/
theorem bracket_append_of_exact (f : V' →ₗ[F] V) (g : V →ₗ[F] V'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) {n' n'' n : ℕ}
    (c' : Module.Basis (Fin n') F V') (c'' : Module.Basis (Fin n'') F V'')
    (c : Module.Basis (Fin n) F V) (e : Fin n'' → V) (he : ∀ j, g (e j) = c'' j)
    (hc : bracket c (Fin.append (fun j => f (c' j)) e) = 1)
    (L' : List V') (L : List V) (hL' : L'.length = n') :
    bracket c (L'.map f ++ L).get = bracket c' L'.get * bracket c'' (L.map g).get := by
  have hgf : ∀ x, g (f x) = 0 := fun x => by
    have : f x ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f x
    exact this
  have hn : n = n' + n'' := by
    by_contra hne
    unfold bracket at hc
    rw [dif_neg hne] at hc
    exact zero_ne_one hc
  subst hn
  by_cases hL : L.length = n''
  · have hW : n' + n'' = (L'.map f ++ L).length := by simp [hL', hL]
    have hW'' : n'' = (L.map g).length := by simp [hL]
    rw [bracket_of_length_eq c _ hW, bracket_of_length_eq c' _ hL'.symm,
      bracket_of_length_eq c'' _ hW'']
    set E₀ : Fin (n' + n'') → V := Fin.append (fun j => f (c' j)) e with hE₀
    have hdet : c.det E₀ = 1 := by
      unfold bracket at hc
      rw [dif_pos rfl] at hc
      exact hc
    obtain ⟨hli, hsp⟩ := (c.is_basis_iff_det).2 (by rw [hdet]; exact isUnit_one)
    let Eb : Module.Basis (Fin (n' + n'')) F V := Module.Basis.mk hli hsp.ge
    have hEb : ⇑Eb = E₀ := Module.Basis.coe_mk hli hsp.ge
    have hcE : c.det = Eb.det := by
      have h1 := AlternatingMap.eq_smul_basis_det Eb c.det
      rw [hEb, hdet, one_smul] at h1
      exact h1
    set W : Fin (n' + n'') → V := (L'.map f ++ L).get ∘ Fin.cast hW with hWdef
    set W' : Fin n' → V' := L'.get ∘ Fin.cast hL'.symm with hW'def
    set W'' : Fin n'' → V'' := (L.map g).get ∘ Fin.cast hW'' with hW''def
    have hWl : ∀ i : Fin n', W (Fin.castAdd n'' i) = f (W' i) := by
      intro i
      simp [hWdef, hW'def, List.getElem_append_left, hL']
    have hWr : ∀ j : Fin n'', g (W (Fin.natAdd n' j)) = W'' j := by
      intro j
      simp [hWdef, hW''def, List.getElem_append_right, hL']
    have hEl : ∀ i : Fin n', Eb (Fin.castAdd n'' i) = f (c' i) := by
      intro i
      rw [hEb, hE₀, Fin.append_left]
    have hEr : ∀ j : Fin n'', Eb (Fin.natAdd n' j) = e j := by
      intro j
      rw [hEb, hE₀, Fin.append_right]
    let T : V →ₗ[F] V := Eb.constr F W
    let T' : V' →ₗ[F] V' := c'.constr F W'
    let T'' : V'' →ₗ[F] V'' := c''.constr F W''
    have hT : ∀ k, T (Eb k) = W k := fun k => Eb.constr_basis F W k
    have hT' : ∀ k, T' (c' k) = W' k := fun k => c'.constr_basis F W' k
    have hT'' : ∀ k, T'' (c'' k) = W'' k := fun k => c''.constr_basis F W'' k
    have h1 : ∀ x, T (f x) = f (T' x) := by
      have : T ∘ₗ f = f ∘ₗ T' := by
        refine c'.ext fun i => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hEl, hT, hWl, hT']
      exact fun x => congrArg (fun φ => φ x) this
    have h2 : ∀ x, g (T x) = T'' (g x) := by
      have : g ∘ₗ T = T'' ∘ₗ g := by
        refine Eb.ext fun k => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hT]
        induction k using Fin.addCases with
        | left i => rw [hWl, hgf, hEl, hgf, map_zero]
        | right j => rw [hWr, hEr, he, hT'']
      exact fun x => congrArg (fun φ => φ x) this
    have : FiniteDimensional F V := Module.Finite.of_basis c
    have hmul := det_eq_det_mul_det_of_exact f g hf hg hex T' T T'' h1 h2
    have e1 : c.det W = LinearMap.det T := by
      have : W = T ∘ Eb := funext fun k => (hT k).symm
      rw [hcE, this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    have e2 : c'.det W' = LinearMap.det T' := by
      have : W' = T' ∘ c' := funext fun k => (hT' k).symm
      rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    have e3 : c''.det W'' = LinearMap.det T'' := by
      have : W'' = T'' ∘ c'' := funext fun k => (hT'' k).symm
      rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    rw [e1, e2, e3, hmul]
  · have h1 : ¬ n' + n'' = (L'.map f ++ L).length := by
      simp only [List.length_append, List.length_map, hL']
      omega
    have h2 : ¬ n'' = (L.map g).length := by
      simp only [List.length_map]
      exact fun h => hL h.symm
    unfold bracket
    rw [dif_neg h1, dif_neg h2, mul_zero]


/-- **Determinants in a short exact sequence, four blocks.** In the setting of
`Torsion.bracket_append_of_exact`, the determinant of `f(A') A f(B') B` is
`(-1)^{|A| |B'|} [A' B' / c'] [g(A) g(B) / c'']`. -/
theorem bracket_four_blocks_of_exact (f : V' →ₗ[F] V) (g : V →ₗ[F] V'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) {n' n'' n : ℕ}
    (c' : Module.Basis (Fin n') F V') (c'' : Module.Basis (Fin n'') F V'')
    (c : Module.Basis (Fin n) F V) (e : Fin n'' → V) (he : ∀ j, g (e j) = c'' j)
    (hc : bracket c (Fin.append (fun j => f (c' j)) e) = 1)
    (A' B' : List V') (A B : List V) (hAB' : A'.length + B'.length = n') :
    bracket c (A'.map f ++ (A ++ (B'.map f ++ B))).get =
      (-1) ^ (A.length * B'.length) *
        (bracket c' (A' ++ B').get * bracket c'' (A.map g ++ B.map g).get) := by
  have h1 : A'.map f ++ (B'.map f ++ (A ++ B)) = (A' ++ B').map f ++ (A ++ B) := by simp
  rw [bracket_swap_blocks, h1, bracket_append_of_exact f g hf hg hex c' c'' c e he hc _ _
    (by rw [List.length_append, hAB']), List.length_map, List.map_append]

end ExactDet

/-!
## Auxiliary choices for the middle complex of a short exact sequence
-/

section Exact

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ}

/-- For a splitting of a complex with empty homology bases, the boundaries `∂(b_{i+1})` span the
cycles of degree `i`. -/
theorem IsSplitting.span_boundarySeq {h : ∀ i, Module.Basis (Fin 0) F (C.homology i)}
    {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i} {z : ∀ i, Fin 0 → C.cycles i}
    (hs : IsSplitting C h b z) (i : ℕ) :
    Submodule.span F (Set.range (boundarySeq C b (i + 1) i)) =
      LinearMap.range (C.iCycles i).hom := by
  have h1 := hs.span_cycles i
  rw [range_finAppend'] at h1
  have h2 : Set.range (fun j : Fin 0 => (C.iCycles i).hom (z i j)) = ∅ := Set.range_eq_empty _
  rw [h2, Set.union_empty] at h1
  exact h1

variable {C' C'' : ChainComplex (ModuleCat.{v} F) ℕ}

/-- A chain map carries cycles to cycles. -/
theorem map_mem_range_iCycles (g : C ⟶ C'') (i : ℕ) {x : C.X i}
    (hx : x ∈ LinearMap.range (C.iCycles i).hom) :
    (g.f i).hom x ∈ LinearMap.range (C''.iCycles i).hom := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(HomologicalComplex.cyclesMap g i).hom y, ?_⟩
  have h := HomologicalComplex.cyclesMap_i g i
  exact congrArg (fun φ => φ.hom y) h

/-- A chain whose image under a chain map that is injective in every degree is a cycle is a
cycle. -/
theorem mem_range_iCycles_of_map (f : C' ⟶ C) (hf : ∀ i, Function.Injective (f.f i).hom) (i : ℕ)
    {w : C'.X i} (hw : (f.f i).hom w ∈ LinearMap.range (C.iCycles i).hom) :
    w ∈ LinearMap.range (C'.iCycles i).hom := by
  cases i with
  | zero => rw [range_iCycles_zero]; trivial
  | succ i =>
    rw [range_iCycles_succ, LinearMap.mem_ker] at hw ⊢
    apply hf i
    rw [map_zero, ← d_f_apply f, hw]

variable (f : C' ⟶ C) (g : C ⟶ C'')

/-- The boundaries of the sequences `f(b'_{i+1}) l_{i+1}`. -/
theorem boundarySeq_append {r' r'' : ℕ → ℕ} (b' : ∀ i, Fin (r' i) → C'.X i)
    (l : ∀ i, Fin (r'' i) → C.X i) (i : ℕ) :
    boundarySeq C (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) (i + 1) i =
      Fin.append (fun j => (f.f i).hom (boundarySeq C' b' (i + 1) i j))
        (boundarySeq C l (i + 1) i) := by
  funext x
  induction x using Fin.addCases with
  | left j => simp [boundarySeq, d_f_apply]
  | right j => simp [boundarySeq]

variable {h' : ∀ i, Module.Basis (Fin 0) F (C'.homology i)}
  {h'' : ∀ i, Module.Basis (Fin 0) F (C''.homology i)} {r' r'' : ℕ → ℕ}
  {b' : ∀ i, Fin (r' i) → C'.X i} {b'' : ∀ i, Fin (r'' i) → C''.X i}
  {z' : ∀ i, Fin 0 → C'.cycles i} {z'' : ∀ i, Fin 0 → C''.cycles i}

/-- In a short exact sequence `0 → C' → C → C'' → 0` of complexes with splittings `b'` and `b''`
of the acyclic complexes `C'` and `C''`, the boundaries of the sequences `f(b'_{i+1}) l_{i+1}`,
for lifts `l` of `b''`, span the cycles of `C`. -/
theorem mem_span_boundarySeq_append (hf : ∀ i, Function.Injective (f.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom)
    (hs' : IsSplitting C' h' b' z') (hs'' : IsSplitting C'' h'' b'' z'')
    (l : ∀ i, Fin (r'' i) → C.X i) (hl : ∀ i j, (g.f i).hom (l i j) = b'' i j) (i : ℕ)
    {x : C.X i} (hx : x ∈ LinearMap.range (C.iCycles i).hom) :
    x ∈ Submodule.span F (Set.range
      (boundarySeq C (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) (i + 1) i)) := by
  rw [boundarySeq_append, range_finAppend']
  -- the image of `x` in `C''` is a combination of the boundaries of `b''`
  have hgx := map_mem_range_iCycles g i hx
  rw [← hs''.span_boundarySeq i] at hgx
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hgx
  set y : C.X i := a.sum fun j t => t • boundarySeq C l (i + 1) i j with hy
  have hgy : (g.f i).hom y = (g.f i).hom x := by
    rw [hy, Finsupp.sum, map_sum, ← ha, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [boundarySeq]
    rw [← d_f_apply g, hl]
  have hy2 : y ∈ Submodule.span F
      (Set.range (fun j => (f.f i).hom (boundarySeq C' b' (i + 1) i j)) ∪
        Set.range (boundarySeq C l (i + 1) i)) := by
    rw [hy]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Or.inr ⟨j, rfl⟩
  have hyc : y ∈ LinearMap.range (C.iCycles i).hom := by
    rw [hy]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine ⟨(C.toCycles (i + 1) i).hom (l (i + 1) j), ?_⟩
    have h := C.toCycles_i (i + 1) i
    exact congrArg (fun φ => φ.hom (l (i + 1) j)) h
  -- the difference comes from a cycle of `C'`
  have hker : x - y ∈ LinearMap.range (f.f i).hom := by
    rw [hex i, LinearMap.mem_ker, map_sub, hgy, sub_self]
  obtain ⟨w, hw⟩ := hker
  have hwc : w ∈ LinearMap.range (C'.iCycles i).hom := by
    apply mem_range_iCycles_of_map f hf i
    rw [hw]
    exact Submodule.sub_mem _ hx hyc
  rw [← hs'.span_boundarySeq i] at hwc
  have hw2 : (f.f i).hom w ∈ Submodule.span F
      (Set.range (fun j => (f.f i).hom (boundarySeq C' b' (i + 1) i j)) ∪
        Set.range (boundarySeq C l (i + 1) i)) := by
    refine Submodule.span_mono Set.subset_union_left ?_
    have := Submodule.mem_map_of_mem (f := (f.f i).hom) hwc
    rwa [Submodule.map_span, ← Set.range_comp] at this
  have := Submodule.add_mem _ hw2 hy2
  rwa [hw, sub_add_cancel] at this

/-- The boundaries of the sequences `f(b'_{i+1}) l_{i+1}` are linearly independent. -/
theorem linearIndependent_boundarySeq_append (hf : ∀ i, Function.Injective (f.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom)
    (hs' : IsSplitting C' h' b' z') (hs'' : IsSplitting C'' h'' b'' z'')
    (l : ∀ i, Fin (r'' i) → C.X i) (hl : ∀ i j, (g.f i).hom (l i j) = b'' i j) (i : ℕ) :
    LinearIndependent F
      (boundarySeq C (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) (i + 1) i) := by
  rw [boundarySeq_append]
  apply linearIndependent_finAppend
  refine linearIndependent_sumElim_of_ker (g.f i).hom ?_ ?_ ?_
  · exact (hs'.2.1 i).map' (f.f i).hom (LinearMap.ker_eq_bot.2 (hf i))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← hex i]
    exact ⟨_, rfl⟩
  · have : (fun j => (g.f i).hom (boundarySeq C l (i + 1) i j)) =
        boundarySeq C'' b'' (i + 1) i := by
      funext j
      simp only [boundarySeq]
      rw [← d_f_apply g, hl]
    rw [this]
    exact hs''.2.1 i

/-- The sequences `f(b'_i) l_i` are auxiliary choices for the middle complex of a short exact
sequence of complexes with acyclic ends. -/
theorem isSplitting_append (hf : ∀ i, Function.Injective (f.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom)
    (hs' : IsSplitting C' h' b' z') (hs'' : IsSplitting C'' h'' b'' z'')
    (l : ∀ i, Fin (r'' i) → C.X i) (hl : ∀ i j, (g.f i).hom (l i j) = b'' i j)
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) (z : ∀ i, Fin 0 → C.cycles i) :
    IsSplitting C h (r := fun i => r' i + r'' i)
      (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) z := by
  refine ⟨?_, linearIndependent_boundarySeq_append f g hf hex hs' hs'' l hl, ?_,
    fun i j => j.elim0⟩
  · show r' 0 + r'' 0 = 0
    rw [hs'.1, hs''.1]
  · rintro i _ ⟨x, rfl⟩
    apply mem_span_boundarySeq_append f g hf hex hs' hs'' l hl i
    refine ⟨(C.toCycles (i + 1) i).hom x, ?_⟩
    have h := C.toCycles_i (i + 1) i
    exact congrArg (fun φ => φ.hom x) h

/-- **The determinants of a short exact sequence of based complexes.** For auxiliary choices
`b'`, `b''` of the acyclic complexes `C'`, `C''` and the choices `f(b'_i) l_i` of `C`, the
determinant `[∂(b_{i+1}) b_i / c_i]` of `C` is the product of those of `C'` and `C''`, up to the
sign `(-1)^{r''_{i+1} r'_i}`. -/
theorem bracket_juxtaposed_append (hf : ∀ i, Function.Injective (f.f i).hom)
    (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom) {n' n'' n : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (c'' : ∀ i, Module.Basis (Fin (n'' i)) F (C''.X i))
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (e : ∀ i, Fin (n'' i) → C.X i)
    (he : ∀ i j, (g.f i).hom (e i j) = c'' i j)
    (hc : ∀ i, bracket (c i) (Fin.append (fun j => (f.f i).hom (c' i j)) (e i)) = 1)
    (hs' : IsSplitting C' h' b' z') (l : ∀ i, Fin (r'' i) → C.X i)
    (hl : ∀ i j, (g.f i).hom (l i j) = b'' i j) (z : ∀ i, Fin 0 → C.cycles i) (i : ℕ) :
    bracket (c i)
        (juxtaposed C (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) z (i + 1) i) =
      (-1) ^ (r'' (i + 1) * r' i) * (bracket (c' i) (juxtaposed C' b' z' (i + 1) i) *
        bracket (c'' i) (juxtaposed C'' b'' z'' (i + 1) i)) := by
  rw [bracket_eq_bracket_ofFn (c i), bracket_eq_bracket_ofFn (c' i),
    bracket_eq_bracket_ofFn (c'' i)]
  have hJ : List.ofFn
      (juxtaposed C (fun i => Fin.append (fun j => (f.f i).hom (b' i j)) (l i)) z (i + 1) i) =
      (List.ofFn (boundarySeq C' b' (i + 1) i)).map (f.f i).hom ++
        (List.ofFn (boundarySeq C l (i + 1) i) ++
          ((List.ofFn (b' i)).map (f.f i).hom ++ List.ofFn (l i))) := by
    unfold juxtaposed
    rw [boundarySeq_append]
    simp [List.ofFn_fin_append, List.map_ofFn, Function.comp_def]
  have hJ' : List.ofFn (juxtaposed C' b' z' (i + 1) i) =
      List.ofFn (boundarySeq C' b' (i + 1) i) ++ List.ofFn (b' i) := by
    unfold juxtaposed
    simp [List.ofFn_fin_append]
  have hJ'' : List.ofFn (juxtaposed C'' b'' z'' (i + 1) i) =
      (List.ofFn (boundarySeq C l (i + 1) i)).map (g.f i).hom ++
        (List.ofFn (l i)).map (g.f i).hom := by
    unfold juxtaposed
    have h1 : (fun j => (g.f i).hom (boundarySeq C l (i + 1) i j)) =
        boundarySeq C'' b'' (i + 1) i := by
      funext j
      simp only [boundarySeq]
      rw [← d_f_apply g, hl]
    have h2 : (fun j => (g.f i).hom (l i j)) = b'' i := funext (hl i)
    simp [List.ofFn_fin_append, List.map_ofFn, Function.comp_def, h1, h2]
  have hn' : (List.ofFn (boundarySeq C' b' (i + 1) i)).length + (List.ofFn (b' i)).length =
      n' i := by
    rw [List.length_ofFn, List.length_ofFn]
    have := hs'.card_eq c' i
    omega
  rw [hJ, hJ', hJ'', bracket_four_blocks_of_exact (f.f i).hom (g.f i).hom (hf i) (hg i) (hex i)
    (c' i) (c'' i) (c i) (e i) (he i) (hc i) _ _ _ _ hn', List.length_ofFn, List.length_ofFn]

end Exact

/-!
## The sign
-/

section Sign

variable {F : Type u} [Field F]

/-- A sign is not changed by the exponents `±1`. -/
theorem neg_one_pow_zpow_neg_one_pow (t k : ℕ) :
    ((-1 : F) ^ t) ^ ((-1 : ℤ) ^ k) = (-1) ^ t := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, zpow_one]
  · rw [h, zpow_neg_one]
    rcases neg_one_pow_eq_or F t with h' | h' <;> rw [h'] <;> simp

/-- The sign `(-1)^{xy}` only depends on the parities of `x` and `y`. -/
theorem neg_one_pow_add_two_mul_mul (x y A B : ℕ) :
    (-1 : F) ^ ((x + 2 * A) * (y + 2 * B)) = (-1) ^ (x * y) := by
  have : (x + 2 * A) * (y + 2 * B) = x * y + 2 * (x * B + A * y + 2 * A * B) := by ring
  rw [this, pow_add, pow_mul (-1 : F) 2, neg_one_sq, one_pow, mul_one]

/-- A telescoping sum: `∑_{j < i} (r_{j+1} + r_j) = r_i + 2 ∑_{j < i} r_j` when `r_0 = 0`. -/
theorem sum_range_succ_add_self (r : ℕ → ℕ) (hr : r 0 = 0) (i : ℕ) :
    ∑ j ∈ Finset.range i, (r (j + 1) + r j) = r i + 2 * ∑ j ∈ Finset.range i, r j := by
  induction i with
  | zero => simp [hr]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

end Sign

/-!
## The multiplicativity
-/

section Multiplicative

variable {F : Type u} [Field F] {C' C C'' : ChainComplex (ModuleCat.{v} F) ℕ}
  (f : C' ⟶ C) (g : C ⟶ C'')

/-- In an acyclic complex every cycle is a boundary. -/
theorem range_iCycles_le_of_acyclic {C : ChainComplex (ModuleCat.{v} F) ℕ} (hC : C.Acyclic)
    (i : ℕ) : LinearMap.range (C.iCycles i).hom ≤ LinearMap.range (C.d (i + 1) i).hom := by
  rintro _ ⟨y, rfl⟩
  rw [← homologyπ_eq_zero_iff]
  have := subsingleton_homology_of_acyclic C hC i
  exact Subsingleton.elim _ _

/-- The quotient complex of a short exact sequence `0 → C' → C → C'' → 0` of complexes with `C'`
and `C` acyclic is acyclic. -/
theorem acyclic_of_exact (hf : ∀ i, Function.Injective (f.f i).hom)
    (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom)
    (hC' : C'.Acyclic) (hC : C.Acyclic) : C''.Acyclic := by
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : C''.homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective C'' i ξ
    rw [homologyπ_eq_zero_iff]
    obtain ⟨x, hx⟩ := hg i ((C''.iCycles i).hom y)
    -- a cycle of `C` over the cycle `y`
    have hcyc : ∃ x₀, (g.f i).hom x₀ = (C''.iCycles i).hom y ∧
        x₀ ∈ LinearMap.range (C.iCycles i).hom := by
      cases i with
      | zero => exact ⟨x, hx, by rw [range_iCycles_zero]; trivial⟩
      | succ i =>
        have hdx : (C.d (i + 1) i).hom x ∈ LinearMap.range (f.f i).hom := by
          rw [hex i, LinearMap.mem_ker, ← d_f_apply g, hx, d_iCycles_apply]
        obtain ⟨w, hw⟩ := hdx
        have hwc : w ∈ LinearMap.range (C'.iCycles i).hom := by
          apply mem_range_iCycles_of_map f hf i
          rw [hw]
          refine ⟨(C.toCycles (i + 1) i).hom x, ?_⟩
          have h := C.toCycles_i (i + 1) i
          exact congrArg (fun φ => φ.hom x) h
        obtain ⟨v, hv⟩ := range_iCycles_le_of_acyclic hC' i hwc
        refine ⟨x - (f.f (i + 1)).hom v, ?_, ?_⟩
        · have : (g.f (i + 1)).hom ((f.f (i + 1)).hom v) = 0 := by
            have : (f.f (i + 1)).hom v ∈ LinearMap.ker (g.f (i + 1)).hom :=
              hex (i + 1) ▸ LinearMap.mem_range_self _ v
            exact this
          rw [map_sub, this, sub_zero, hx]
        · rw [range_iCycles_succ, LinearMap.mem_ker, map_sub, d_f_apply f, hv, hw, sub_self]
    obtain ⟨x₀, hx₀, hx₀c⟩ := hcyc
    obtain ⟨u, hu⟩ := range_iCycles_le_of_acyclic hC i hx₀c
    exact ⟨(g.f (i + 1)).hom u, by rw [d_f_apply g, hu, hx₀]⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

/-- **Multiplicativity of the torsion** (Turaev, (2.2.c)). Let `0 → C' → C → C'' → 0` be a short
exact sequence of acyclic based complexes that vanish above degree `m`, with compatible bases:
`c_i` is equivalent to `c'_i` followed by a lift `e_i` of `c''_i`. Then
`τ(C) = (-1)^{ν} τ(C') τ(C'')` with `ν = ∑_{i=0}^{m} α_i(C'') α_{i-1}(C')`, where
`α_i = ∑_{j ≤ i} dim C_j`. -/
theorem torsion_eq_mul_of_exact (hf : ∀ i, Function.Injective (f.f i).hom)
    (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom) {n' n'' n : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (c'' : ∀ i, Module.Basis (Fin (n'' i)) F (C''.X i))
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (e : ∀ i, Fin (n'' i) → C.X i)
    (he : ∀ i j, (g.f i).hom (e i j) = c'' i j)
    (hc : ∀ i, bracket (c i) (Fin.append (fun j => (f.f i).hom (c' i j)) (e i)) = 1)
    (h' : ∀ i, Module.Basis (Fin 0) F (C'.homology i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i))
    (h'' : ∀ i, Module.Basis (Fin 0) F (C''.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h =
      (-1) ^ (∑ i ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (i + 1), n'' j) * ∑ j ∈ Finset.range i, n' j) *
        (torsion C' c' h' * torsion C'' c'' h'') := by
  have hn : ∀ i, n i = n' i + n'' i := by
    intro i
    by_contra hne
    have h1 := hc i
    unfold bracket at h1
    rw [dif_neg hne] at h1
    exact zero_ne_one h1
  have hm' : ∀ i, m < i → n' i = 0 := fun i hi => by
    have h1 := hm i hi
    have h2 := hn i
    omega
  have hm'' : ∀ i, m < i → n'' i = 0 := fun i hi => by
    have h1 := hm i hi
    have h2 := hn i
    omega
  have : ∀ i, Module.Finite F (C'.X i) := fun i => Module.Finite.of_basis (c' i)
  have : ∀ i, Module.Finite F (C''.X i) := fun i => Module.Finite.of_basis (c'' i)
  obtain ⟨r', b', z', hs'⟩ := exists_isSplitting C' h'
  obtain ⟨r'', b'', z'', hs''⟩ := exists_isSplitting C'' h''
  have hlift : ∀ i j, ∃ x, (g.f i).hom x = b'' i j := fun i j => hg i _
  choose l hl using hlift
  have hs := isSplitting_append f g hf hex hs' hs'' l hl h (fun _ j => j.elim0)
  rw [torsion_eq_prod hs c m hm, torsion_eq_prod hs' c' m hm', torsion_eq_prod hs'' c'' m hm'']
  rw [Finset.prod_congr rfl fun i _ => by
    rw [bracket_juxtaposed_append f g hf hg hex c' c'' c e he hc hs' l hl, mul_zpow, mul_zpow,
      neg_one_pow_zpow_neg_one_pow]]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e1 : ∑ j ∈ Finset.range (i + 1), n'' j =
      r'' (i + 1) + 2 * ∑ j ∈ Finset.range (i + 1), r'' j := by
    rw [← sum_range_succ_add_self r'' hs''.1 (i + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hs''.card_eq c'' j
    omega
  have e2 : ∑ j ∈ Finset.range i, n' j = r' i + 2 * ∑ j ∈ Finset.range i, r' j := by
    rw [← sum_range_succ_add_self r' hs'.1 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hs'.card_eq c' j
    omega
  rw [e1, e2, neg_one_pow_add_two_mul_mul]

end Multiplicative


end Torsion
