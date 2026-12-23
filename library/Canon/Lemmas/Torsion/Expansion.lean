/-
The torsion of an expansion of a based chain complex.
-/
import Canon.Lemmas.Torsion.Multiplicative
import Canon.Lemmas.Torsion.SignChange

/-!
# The torsion of an expansion

Let `ι : C → C'` be a chain map of based chain complexes over a field, and let `s_i` be sequences
of `σ_i` vectors of `C'_i`, with `s_0` empty, such that for every `i` the sequence

`ι(c_i) ∂(s_{i+1}) s_i`

has a non-zero determinant `δ_i` in the basis `c'_i` of `C'_i`. Then `ι` is injective, and the
quotient `C' / ι(C)` is the acyclic complex spanned by the vectors `s_i` and their boundaries:
`C'` is an expansion of `C`. Subdividing a cell of a CW complex expands the cellular chain
complex in this way, with `δ_i = ±1`.

* `Torsion.bracket_map_append`: `[f(L') e / c] = [L' / c'] [f(c') e / c]`.
* `Torsion.IsSplitting.expansion`: auxiliary choices `b`, `z` of `C` give the auxiliary choices
  `ι(b_i) s_i`, `ι(z_i)` of `C'`.
* `Torsion.exists_basis_homologyMap_of_expansion`: `ι` carries bases of the homology of `C` to
  bases of the homology of `C'`; `Torsion.acyclic_iff_of_expansion`: `C'` is acyclic exactly when
  `C` is.
* `Torsion.torsion_eq_mul_of_expansion`:
  `τ(C') = ∏_i ((-1)^{σ_{i+1} (k_i + r_i)} δ_i)^{(-1)^{i+1}} τ(C)`.
* `Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_expansion`: for expansions of a
  complex over a field and of a complex with based homology over an ordered field, with the same
  numbers `n_i`, `σ_i` and the same signs `δ_i = ±1`, the product of the torsion of the first
  with the sign of the sign-refined torsion of the second does not change.
-/

open CategoryTheory

namespace Torsion

universe u v w v'

/-!
## Determinants along an inclusion
-/

section Det

variable {F : Type u} [Field F] {V' : Type v} {V : Type w} [AddCommGroup V'] [Module F V']
  [AddCommGroup V] [Module F V]

/-- A sequence with a non-zero determinant is linearly independent and spans the space. -/
theorem linearIndependent_and_span_of_bracket_ne_zero {n N : ℕ} (c : Module.Basis (Fin n) F V)
    (v : Fin N → V) (h : bracket c v ≠ 0) :
    LinearIndependent F v ∧ ⊤ ≤ Submodule.span F (Set.range v) := by
  by_cases hN : n = N
  · subst hN
    unfold bracket at h
    rw [dif_pos rfl] at h
    obtain ⟨hli, hsp⟩ := (c.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 h)
    exact ⟨hli, hsp.ge⟩
  · exact absurd (by unfold bracket; rw [dif_neg hN]) h

/-- A sequence with a non-zero determinant has as many vectors as the basis. -/
theorem card_eq_of_bracket_ne_zero {n N : ℕ} (c : Module.Basis (Fin n) F V)
    (v : Fin N → V) (h : bracket c v ≠ 0) : n = N := by
  by_contra hN
  exact h (by unfold bracket; rw [dif_neg hN])

/-- **Determinants along an inclusion.** Let `f : V' → V` be linear, `c'` a basis of `V'` and `e`
a sequence of vectors of `V` such that `f(c') e` has a non-zero determinant in the basis `c` of
`V`. For a sequence `L'` of vectors of `V'`, `[f(L') e / c] = [L' / c'] [f(c') e / c]`. -/
theorem bracket_map_append (f : V' →ₗ[F] V) {n' n q : ℕ} (c' : Module.Basis (Fin n') F V')
    (c : Module.Basis (Fin n) F V) (e : Fin q → V)
    (hdet : bracket c (Fin.append (fun j => f (c' j)) e) ≠ 0) (L' : List V') :
    bracket c (L'.map f ++ List.ofFn e).get =
      bracket c' L'.get * bracket c (Fin.append (fun j => f (c' j)) e) := by
  obtain rfl := card_eq_of_bracket_ne_zero c _ hdet
  by_cases hL : L'.length = n'
  · subst hL
    have hW : L'.length + q = (L'.map f ++ List.ofFn e).length := by simp
    rw [bracket_of_length_eq c _ hW, bracket_of_length_eq c' _ rfl]
    set E₀ : Fin (L'.length + q) → V := Fin.append (fun j => f (c' j)) e with hE₀
    have hbr : bracket c E₀ = c.det E₀ := by
      unfold bracket
      rw [dif_pos rfl]
      rfl
    rw [hbr] at hdet ⊢
    obtain ⟨hli, hsp⟩ := (c.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hdet)
    let Eb : Module.Basis (Fin (L'.length + q)) F V := Module.Basis.mk hli hsp.ge
    have hEb : ⇑Eb = E₀ := Module.Basis.coe_mk hli hsp.ge
    set W : Fin (L'.length + q) → V := (L'.map f ++ List.ofFn e).get ∘ Fin.cast hW with hWdef
    set J : Fin L'.length → V' := L'.get ∘ Fin.cast rfl with hJdef
    have hWl : ∀ i : Fin L'.length, W (Fin.castAdd q i) = f (J i) := by
      intro i
      simp [hWdef, hJdef, List.getElem_append_left]
    have hWr : ∀ j : Fin q, W (Fin.natAdd L'.length j) = e j := by
      intro j
      simp [hWdef, List.getElem_append_right]
    have hEl : ∀ i : Fin L'.length, Eb (Fin.castAdd q i) = f (c' i) := by
      intro i
      rw [hEb, hE₀, Fin.append_left]
    have hEr : ∀ j : Fin q, Eb (Fin.natAdd L'.length j) = e j := by
      intro j
      rw [hEb, hE₀, Fin.append_right]
    let T : V →ₗ[F] V := Eb.constr F W
    let T' : V' →ₗ[F] V' := c'.constr F J
    have hT : ∀ k, T (Eb k) = W k := fun k => Eb.constr_basis F W k
    have hT' : ∀ k, T' (c' k) = J k := fun k => c'.constr_basis F J k
    have h1 : ∀ x, T (f x) = f (T' x) := by
      have : T ∘ₗ f = f ∘ₗ T' := by
        refine c'.ext fun i => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hEl, hT, hWl, hT']
      exact fun x => congrArg (fun φ => φ x) this
    -- a retraction of `f`
    let g : V →ₗ[F] V' := Eb.constr F (Fin.append (⇑c') fun _ : Fin q => (0 : V'))
    have hgf : ∀ x, g (f x) = x := by
      have : g ∘ₗ f = LinearMap.id := by
        refine c'.ext fun i => ?_
        rw [LinearMap.comp_apply, ← hEl, Eb.constr_basis, Fin.append_left, LinearMap.id_apply]
      exact fun x => congrArg (fun φ => φ x) this
    have hf : Function.Injective f := Function.LeftInverse.injective hgf
    -- `T` induces the identity on the quotient by the image of `f`
    have h2 : ∀ x, (LinearMap.range f).mkQ (T x) =
        (LinearMap.id : (V ⧸ LinearMap.range f) →ₗ[F] _) ((LinearMap.range f).mkQ x) := by
      have : (LinearMap.range f).mkQ ∘ₗ T = (LinearMap.range f).mkQ := by
        refine Eb.ext fun k => ?_
        rw [LinearMap.comp_apply, hT]
        induction k using Fin.addCases with
        | left i =>
          rw [hWl, hEl, Submodule.mkQ_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f _),
            (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f _)]
        | right j => rw [hWr, hEr]
      exact fun x => congrArg (fun φ => φ x) this
    have : FiniteDimensional F V := Module.Finite.of_basis c
    have hmul := det_eq_det_mul_det_of_exact f (LinearMap.range f).mkQ hf
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm T' T LinearMap.id h1 h2
    rw [LinearMap.det_id, mul_one] at hmul
    have e1 : c.det W = LinearMap.det T * c.det E₀ := by
      have : W = T ∘ Eb := funext fun k => (hT k).symm
      rw [this, Module.Basis.det_comp, hEb]
    have e2 : c'.det J = LinearMap.det T' := by
      have : J = T' ∘ c' := funext fun k => (hT' k).symm
      rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    rw [e1, e2, hmul]
  · have h1 : ¬ n' + q = (L'.map f ++ List.ofFn e).length := by
      simp only [List.length_append, List.length_map, List.length_ofFn]
      omega
    have h2 : ¬ n' = L'.length := fun h => hL h.symm
    unfold bracket
    rw [dif_neg h1, dif_neg h2, zero_mul]

end Det

/-!
## The splitting of an expansion
-/

section Expansion

variable {F : Type u} [Field F] {C C' : ChainComplex (ModuleCat.{v} F) ℕ}

/-- The sequence `ι(c_i) ∂(s_{i+1}) s_i` of vectors of `C'_i`, for a chain map `ι : C → C'`, the
bases `c_i` of the chain spaces of `C` and sequences `s_i` of vectors of `C'_i`. -/
noncomputable def expansionSeq (ι : C ⟶ C') {n σ : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (s : ∀ i, Fin (σ i) → C'.X i) (i : ℕ) :
    Fin (n i + (σ (i + 1) + σ i)) → C'.X i :=
  Fin.append (fun j => (ι.f i).hom (c i j)) (Fin.append (boundarySeq C' s (i + 1) i) (s i))

variable (ι : C ⟶ C') {n n' σ k : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
  (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i)) (s : ∀ i, Fin (σ i) → C'.X i)

/-- **The determinants of an expansion.** For sequences `b_i` of vectors of `C_i` and cycles
`z_i`, the sequences `ι(b_i) s_i` and the cycles `ι(z_i)` of `C'` have the determinant
`[∂(ι(b_{i+1}) s_{i+1}) ι(z_i) ι(b_i) s_i / c'_i] =
(-1)^{σ_{i+1} (k_i + r_i)} [∂(b_{i+1}) z_i b_i / c_i] [ι(c_i) ∂(s_{i+1}) s_i / c'_i]`. -/
theorem bracket_juxtaposed_expansion {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → C.X i)
    (z : ∀ i, Fin (k i) → C.cycles i) (i : ℕ)
    (hdet : bracket (c' i) (expansionSeq ι c s i) ≠ 0) :
    bracket (c' i) (juxtaposed C' (fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
        (fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) (i + 1) i) =
      (-1) ^ (σ (i + 1) * (k i + r i)) *
        (bracket (c i) (juxtaposed C b z (i + 1) i) * bracket (c' i) (expansionSeq ι c s i)) := by
  rw [bracket_eq_bracket_ofFn (c' i), bracket_eq_bracket_ofFn (c i)]
  have hJ' : List.ofFn (juxtaposed C' (fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
      (fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) (i + 1) i) =
      (List.ofFn (boundarySeq C b (i + 1) i)).map (ι.f i).hom ++
        (List.ofFn (boundarySeq C' s (i + 1) i) ++
          (((List.ofFn fun j => (C.iCycles i).hom (z i j)).map (ι.f i).hom ++
            (List.ofFn (b i)).map (ι.f i).hom) ++ List.ofFn (s i))) := by
    unfold juxtaposed
    rw [boundarySeq_append]
    simp [List.ofFn_fin_append, List.map_ofFn, Function.comp_def, iCycles_cyclesMap_apply]
  have hJ : (List.ofFn (boundarySeq C b (i + 1) i)).map (ι.f i).hom ++
        (((List.ofFn fun j => (C.iCycles i).hom (z i j)).map (ι.f i).hom ++
            (List.ofFn (b i)).map (ι.f i).hom) ++
          (List.ofFn (boundarySeq C' s (i + 1) i) ++ List.ofFn (s i))) =
      (List.ofFn (juxtaposed C b z (i + 1) i)).map (ι.f i).hom ++
        List.ofFn (Fin.append (boundarySeq C' s (i + 1) i) (s i)) := by
    unfold juxtaposed
    simp [List.ofFn_fin_append]
  rw [hJ', bracket_swap_blocks, hJ, bracket_map_append (ι.f i).hom (c i) (c' i) _ hdet,
    List.length_ofFn, List.length_append, List.length_map, List.length_map, List.length_ofFn,
    List.length_ofFn]
  rfl

variable {c c' s} {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)} {r : ℕ → ℕ}
  {b : ∀ i, Fin (r i) → C.X i} {z : ∀ i, Fin (k i) → C.cycles i}

/-- For auxiliary choices `b`, `z` of `C`, the sequences `∂(b'_{i+1}) z'_i b'_i` of the sequences
`b'_i = ι(b_i) s_i` and the cycles `z'_i = ι(z_i)` are bases of the chain spaces of `C'`. -/
theorem IsSplitting.bracket_expansion_ne_zero (hs : IsSplitting C h b z)
    (hdet : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0) (i : ℕ) :
    bracket (c' i) (juxtaposed C' (fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
        (fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) (i + 1) i) ≠ 0 := by
  rw [bracket_juxtaposed_expansion ι c c' s b z i (hdet i)]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (mul_ne_zero (hs.bracket_ne_zero c i) (hdet i))

/-- **The auxiliary choices of an expansion.** For auxiliary choices `b`, `z` of `C`, the
sequences `ι(b_i) s_i` and the cycles `ι(z_i)` are auxiliary choices of `C'`, for every basis of
the homology of `C'` that consists of the images of the vectors of the basis of the homology of
`C`. -/
theorem IsSplitting.expansion (hs : IsSplitting C h b z) (hσ : σ 0 = 0)
    (hdet : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0)
    (h' : ∀ i, Module.Basis (Fin (k i)) F (C'.homology i))
    (hh : ∀ i j, h' i j = (HomologicalComplex.homologyMap ι i).hom (h i j)) :
    IsSplitting C' h' (r := fun i => r i + σ i)
      (fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
      (fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) := by
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (c' i) _
    (hs.bracket_expansion_ne_zero ι hdet i)
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · show r 0 + σ 0 = 0
    rw [hs.1, hσ]
  · exact linearIndependent_boundary_of_adapted
      (b := fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
      (z := fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) (fun i => (hbasis i).1) i
  · exact range_d_le_span_of_adapted
      (b := fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
      (z := fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) (fun i => (hbasis i).2) i
  · rw [hh, ← hs.2.2.2 i j, homologyπ_cyclesMap_apply]


variable (c c' s)

/-- The number of vectors of the basis of `C'_i` is `n_i + σ_{i+1} + σ_i`. -/
theorem card_eq_of_expansion (i : ℕ) (hdet : bracket (c' i) (expansionSeq ι c s i) ≠ 0) :
    n' i = n i + (σ (i + 1) + σ i) :=
  card_eq_of_bracket_ne_zero (c' i) _ hdet

/-- **The homology of an expansion.** Let `ι : C → C'` be a chain map of based complexes and
`s_i` sequences of vectors of `C'_i`, with `s_0` empty, such that every sequence
`ι(c_i) ∂(s_{i+1}) s_i` has a non-zero determinant in the basis `c'_i`. Then `ι` carries every
basis of the homology of `C` to a basis of the homology of `C'`. -/
theorem exists_basis_homologyMap_of_expansion (hσ : σ 0 = 0)
    (hdet : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0)
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    ∃ h' : ∀ i, Module.Basis (Fin (k i)) F (C'.homology i),
      ∀ i j, h' i j = (HomologicalComplex.homologyMap ι i).hom (h i j) := by
  have : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (c' i) _
    (hs.bracket_expansion_ne_zero ι hdet i)
  have h0 : r 0 + σ 0 = 0 := by rw [hs.1, hσ]
  have hli := fun i => linearIndependent_homologyπ_of_adapted
    (b := fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
    (z := fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j))
    (fun i => (hbasis i).1) (fun i => (hbasis i).2) i
  have hsp := fun i => span_homologyπ_of_adapted (r := fun i => r i + σ i)
    (b := fun i => Fin.append (fun j => (ι.f i).hom (b i j)) (s i))
    (z := fun i j => (HomologicalComplex.cyclesMap ι i).hom (z i j)) h0
    (fun i => (hbasis i).1) (fun i => (hbasis i).2) i
  refine ⟨fun i => Module.Basis.mk (hli i) (hsp i), fun i j => ?_⟩
  rw [Module.Basis.mk_apply, homologyπ_cyclesMap_apply, hs.2.2.2 i j]

/-- **The torsion of an expansion.** Let `ι : C → C'` be a chain map of based complexes with
based homology that vanish above degree `m`, and `s_i` sequences of `σ_i` vectors of `C'_i`, with
`s_0` empty, such that every sequence `ι(c_i) ∂(s_{i+1}) s_i` has a non-zero determinant `δ_i` in
the basis `c'_i`, and let the basis of the homology of `C'` consist of the images of the vectors
of the basis of the homology of `C`. Then
`τ(C') = ∏_{i=0}^{m} ((-1)^{σ_{i+1} (k_i + r_i)} δ_i)^{(-1)^{i+1}} τ(C)`, where `r_i` is the rank
of `∂ : C_i → C_{i-1}` and `k_i` the dimension of `H_i(C)`. -/
theorem torsion_eq_mul_of_expansion (hσ : σ 0 = 0) (δ : ℕ → F) (hδ : ∀ i, δ i ≠ 0)
    (hdet : ∀ i, bracket (c' i) (expansionSeq ι c s i) = δ i)
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i))
    (h' : ∀ i, Module.Basis (Fin (k i)) F (C'.homology i))
    (hh : ∀ i j, h' i j = (HomologicalComplex.homologyMap ι i).hom (h i j))
    (m : ℕ) (hm : ∀ i, m < i → n' i = 0) :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ (∀ i, n i = r (i + 1) + k i + r i) ∧
      torsion C' c' h' = (∏ i ∈ Finset.range (m + 1),
        ((-1) ^ (σ (i + 1) * (k i + r i)) * δ i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h := by
  have hdet' : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0 := fun i => by
    rw [hdet i]
    exact hδ i
  have : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  refine ⟨r, hs.1, hs.card_eq c, ?_⟩
  have hs' := hs.expansion ι hσ hdet' h' hh
  have hmn : ∀ i, m < i → n i = 0 := fun i hi => by
    have h1 := card_eq_of_expansion ι c c' s i (hdet' i)
    have h2 := hm i hi
    omega
  rw [torsion_eq_prod hs' c' m hm, torsion_eq_prod hs c m hmn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bracket_juxtaposed_expansion ι c c' s b z i (hdet' i), hdet i, ← mul_zpow]
  congr 1
  ring

/-- The homology spaces of a complex of finite-dimensional spaces are finite-dimensional. -/
theorem finite_homology (C : ChainComplex (ModuleCat.{v} F) ℕ) [∀ i, Module.Finite F (C.X i)]
    (i : ℕ) : Module.Finite F (C.homology i) := by
  have : Module.Finite F (C.cycles i) :=
    Module.Finite.of_injective (C.iCycles i).hom (iCycles_injective C i)
  exact Module.Finite.of_surjective (C.homologyπ i).hom (homologyπ_surjective C i)

/-- An expansion `C'` of a based complex `C` is acyclic exactly when `C` is. -/
theorem acyclic_iff_of_expansion (hσ : σ 0 = 0)
    (hdet : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0) : C'.Acyclic ↔ C.Acyclic := by
  have : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  have : ∀ i, Module.Finite F (C.homology i) := finite_homology C
  obtain ⟨h', -⟩ := exists_basis_homologyMap_of_expansion ι c c' s hσ hdet
    (fun i => Module.finBasis F (C.homology i))
  constructor
  · intro hC'
    apply acyclic_of_subsingleton_homology
    intro i
    have := subsingleton_homology_of_acyclic C' hC' i
    exact (card_eq_zero_iff_subsingleton (Module.finBasis F (C.homology i))).1
      ((card_eq_zero_iff_subsingleton (h' i)).2 this)
  · intro hC
    apply acyclic_of_subsingleton_homology
    intro i
    have := subsingleton_homology_of_acyclic C hC i
    exact (card_eq_zero_iff_subsingleton (h' i)).1
      ((card_eq_zero_iff_subsingleton (Module.finBasis F (C.homology i))).2 this)

end Expansion

/-!
## The sign of the sign-refined torsion under an expansion
-/

section Parity

/-- The ranks of the differentials of two complexes with chain spaces of the same dimensions,
the first acyclic and the second with homology of dimensions `k`: `rK_i + rF_i` has the parity of
`∑_{j < i} k_j`. -/
theorem even_rank_add_rank_add_sum {n k rF rK : ℕ → ℕ} (hF0 : rF 0 = 0) (hK0 : rK 0 = 0)
    (hF : ∀ i, n i = rF (i + 1) + 0 + rF i) (hK : ∀ i, n i = rK (i + 1) + k i + rK i) (i : ℕ) :
    Even (rK i + rF i + ∑ j ∈ Finset.range i, k j) := by
  induction i with
  | zero => simp [hF0, hK0]
  | succ i ih =>
    have h1 := hF i
    have h2 := hK i
    rw [Finset.sum_range_succ]
    have h3 : Even ((rK (i + 1) + rF (i + 1) + (∑ j ∈ Finset.range i, k j + k i)) +
        (rK i + rF i + ∑ j ∈ Finset.range i, k j)) :=
      ⟨n i + ∑ j ∈ Finset.range i, k j, by omega⟩
    exact (Nat.even_add.1 h3).2 ih

/-- The signs of an expansion cancel: the exponents `N(C')` and `N(C)` of the sign-refined
torsions and the exponents of the signs of the two torsion formulas have an even sum. -/
theorem even_exponent_add_of_expansion {n n' σ k rF rK : ℕ → ℕ} (hσ : σ 0 = 0)
    (hn' : ∀ i, n' i = n i + (σ (i + 1) + σ i)) (hF0 : rF 0 = 0) (hK0 : rK 0 = 0)
    (hF : ∀ i, n i = rF (i + 1) + 0 + rF i) (hK : ∀ i, n i = rK (i + 1) + k i + rK i) (m : ℕ) :
    Even (signRefinedTorsion.exponent m n' k +
      ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (k i + rK i) +
      ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (0 + rF i) + signRefinedTorsion.exponent m n k) := by
  unfold signRefinedTorsion.exponent
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun i _ => ?_
  have hA : ∑ j ∈ Finset.range (i + 1), n' j =
      ∑ j ∈ Finset.range (i + 1), n j + (σ (i + 1) + 2 * ∑ j ∈ Finset.range (i + 1), σ j) := by
    rw [← sum_range_succ_add_self σ hσ (i + 1), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hn' j
  obtain ⟨t, ht⟩ := even_rank_add_rank_add_sum hF0 hK0 hF hK i
  rw [hA, Finset.sum_range_succ (fun j => k j) i]
  have h3 : σ (i + 1) * (rK i + rF i + ∑ j ∈ Finset.range i, k j) = σ (i + 1) * (t + t) := by
    rw [ht]
  refine ⟨(∑ j ∈ Finset.range (i + 1), n j) * (∑ j ∈ Finset.range i, k j + k i) +
    (∑ j ∈ Finset.range (i + 1), σ j) * (∑ j ∈ Finset.range i, k j + k i) +
    σ (i + 1) * (k i + t), ?_⟩
  nlinarith [h3]

end Parity

section Cancellation

variable {F : Type u} [Field F]

/-- A product of signs with exponents `±1`, as one sign. -/
theorem prod_neg_one_pow_mul_intUnits_zpow (x : ℕ → ℕ) (ε : ℕ → ℤˣ) (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), ((-1 : F) ^ x i * ((ε i : ℤ) : F)) ^ ((-1 : ℤ) ^ (i + 1)) =
      ((((-1 : ℤˣ) ^ (∑ i ∈ Finset.range (m + 1), x i) *
        ∏ i ∈ Finset.range (m + 1), ε i : ℤˣ) : ℤ) : F) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (-1 : F) ^ x i * ((ε i : ℤ) : F) = ((((-1 : ℤˣ) ^ x i * ε i : ℤˣ) : ℤ) : F) := by
    push_cast
    rfl
  rw [h1, intUnits_cast_zpow_neg_one_pow]

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {C C' : ChainComplex (ModuleCat.{v} F) ℕ} {D D' : ChainComplex (ModuleCat.{v'} K) ℕ}

/-- **The sign of the sign-refined torsion cancels the sign of an expansion.** Let `C → C'` be an
expansion of based complexes over a field `F` and `D → D'` an expansion of based complexes with
based homology over an ordered field `K`, with chain spaces of the same dimensions and sequences
`s_i`, `t_i` of the same lengths, such that the determinants of the sequences
`ι(c_i) ∂(s_{i+1}) s_i` are the same signs `ε_i` for both, and let the basis of the homology of
`D'` consist of the images of the vectors of the basis of the homology of `D`. Then the product
of the sign of the sign-refined torsion of `D'` with the torsion of `C'` is the product of the
sign of the sign-refined torsion of `D` with the torsion of `C`. -/
theorem coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_expansion
    (ι : C ⟶ C') (κ : D ⟶ D') {n n' σ k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (d : ∀ i, Module.Basis (Fin (n i)) K (D.X i)) (d' : ∀ i, Module.Basis (Fin (n' i)) K (D'.X i))
    (s : ∀ i, Fin (σ i) → C'.X i) (t : ∀ i, Fin (σ i) → D'.X i) (hσ : σ 0 = 0) (ε : ℕ → ℤˣ)
    (hc : ∀ i, bracket (c' i) (expansionSeq ι c s i) = ((ε i : ℤ) : F))
    (hd : ∀ i, bracket (d' i) (expansionSeq κ d t i) = ((ε i : ℤ) : K))
    (h : ∀ i, Module.Basis (Fin (k i)) K (D.homology i))
    (h' : ∀ i, Module.Basis (Fin (k i)) K (D'.homology i))
    (hh : ∀ i j, h' i j = (HomologicalComplex.homologyMap κ i).hom (h i j))
    (m : ℕ) (hm : ∀ i, m < i → n' i = 0) :
    ((SignType.sign (signRefinedTorsion m D' d' h') : SignType) : F) * acyclicTorsion C' c' =
      ((SignType.sign (signRefinedTorsion m D d h) : SignType) : F) * acyclicTorsion C c := by
  have hεF : ∀ i, ((ε i : ℤ) : F) ≠ 0 := fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h <;> rw [h] <;> simp
  have hεK : ∀ i, ((ε i : ℤ) : K) ≠ 0 := fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h <;> rw [h] <;> simp
  have hcne : ∀ i, bracket (c' i) (expansionSeq ι c s i) ≠ 0 := fun i => by
    rw [hc]
    exact hεF i
  by_cases hC : C.Acyclic
  · have hC' : C'.Acyclic := (acyclic_iff_of_expansion ι c c' s hσ hcne).2 hC
    obtain ⟨rF, hF0, hF, hτF⟩ := torsion_eq_mul_of_expansion ι c c' s hσ _ hεF hc
      (emptyHomologyBasis C hC) (emptyHomologyBasis C' hC') (fun i j => j.elim0) m hm
    obtain ⟨rK, hK0, hK, hτK⟩ := torsion_eq_mul_of_expansion κ d d' t hσ _ hεK hd h h' hh m hm
    rw [prod_neg_one_pow_mul_intUnits_zpow] at hτF hτK
    have hsq : (∏ i ∈ Finset.range (m + 1), ε i) * ∏ i ∈ Finset.range (m + 1), ε i = 1 :=
      Int.units_mul_self _
    have heven := even_exponent_add_of_expansion hσ
      (fun i => card_eq_of_expansion ι c c' s i (hcne i)) hF0 hK0 hF hK m
    -- the two sign-refined torsions of `D'` and `D` as signs times the torsion of `D`
    have h1 : signRefinedTorsion m D' d' h' =
        ((((-1 : ℤˣ) ^ (signRefinedTorsion.exponent m n' k +
          ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (k i + rK i)) *
            ∏ i ∈ Finset.range (m + 1), ε i : ℤˣ) : ℤ) : K) * torsion D d h := by
      rw [signRefinedTorsion_eq_neg_one_pow_mul m D' d' h' hm, hτK, ← mul_assoc]
      congr 1
      push_cast
      rw [pow_add, mul_assoc]
    have h2 : signRefinedTorsion m D d h =
        ((((-1 : ℤˣ) ^ signRefinedTorsion.exponent m n k : ℤˣ) : ℤ) : K) * torsion D d h := by
      rw [signRefinedTorsion_eq_neg_one_pow_mul m D d h fun i hi => by
        have := card_eq_of_expansion ι c c' s i (hcne i)
        have := hm i hi
        omega]
      push_cast
      rfl
    rw [h1, h2, coe_sign_intUnits_mul, coe_sign_intUnits_mul,
      acyclicTorsion_eq_torsion c' (emptyHomologyBasis C' hC'),
      acyclicTorsion_eq_torsion c (emptyHomologyBasis C hC), hτF]
    have h3 : (-1 : ℤˣ) ^ (signRefinedTorsion.exponent m n' k +
          ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (k i + rK i)) *
            (∏ i ∈ Finset.range (m + 1), ε i) *
        ((-1 : ℤˣ) ^ (∑ i ∈ Finset.range (m + 1), σ (i + 1) * (0 + rF i)) *
          ∏ i ∈ Finset.range (m + 1), ε i) = (-1 : ℤˣ) ^ signRefinedTorsion.exponent m n k := by
      rw [mul_mul_mul_comm, hsq, mul_one, ← pow_add]
      have h4 : ((-1 : ℤˣ) ^ (signRefinedTorsion.exponent m n' k +
          ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (k i + rK i) +
          ∑ i ∈ Finset.range (m + 1), σ (i + 1) * (0 + rF i))) *
          (-1 : ℤˣ) ^ signRefinedTorsion.exponent m n k = 1 := by
        rw [← pow_add]
        exact heven.neg_one_pow
      exact mul_eq_one_iff_eq_inv.1 h4 |>.trans (Int.units_inv_eq_self _)
    rw [← h3]
    push_cast
    ring
  · have hC' : ¬ C'.Acyclic := fun hC' => hC ((acyclic_iff_of_expansion ι c c' s hσ hcne).1 hC')
    rw [acyclicTorsion_of_not_acyclic c' hC', acyclicTorsion_of_not_acyclic c hC, mul_zero,
      mul_zero]

end Cancellation

end Torsion
