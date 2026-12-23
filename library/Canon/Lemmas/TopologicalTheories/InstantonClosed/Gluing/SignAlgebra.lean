/-
Signs of concatenated borders, of borders of a product operator and of transports carried along
linear equivalences.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAssoc
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy

/-!
# The algebra of signs of glued framings

The borders of a glued trajectory are concatenations of borders of its pieces, carried along
translations and conjugations.  The results here compare their orientations.

* `FarTopology.InstantonClosed.transportSign_map_iff`: transported signs along linear
  equivalences of unknowns and right-hand sides.
* `FarTopology.InstantonClosed.relSign_append_assoc`: bracketing changes no sign.
* `FarTopology.InstantonClosed.relSign_append_comm`: the sign of exchanging two borders.
* `FarTopology.InstantonClosed.relSign_append_prod`: the sign of a product is the product.
-/

open Set SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- A border carried along two maps and back along their left inverses. -/
theorem transport_transport_of_leftInverse {e e' : T → T} {a a' : U → U}
    (he : ∀ w, e' (e w) = w) (ha : ∀ u, a (a' u) = u) (b : Border U T) :
    (b.transport e a).transport e' a' = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [Border.transport, he, ha]
  rfl

/-- Intertwining linear equivalences carry a transported sign forward. -/
theorem transportSign_map (eU : U ≃ₗ[ℝ] U) (eT : T ≃ₗ[ℝ] T) {D : ℝ → U → T}
    {D' : ℝ → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0, D' t (eU u) = eT (D t u)) {f g : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 f g s) :
    TransportSign D' (eU '' U0) (eT '' T0) {q | q ∘ eU ∈ Q0} (f.transport eT eU.symm)
      (g.transport eT eU.symm) s := by
  let C : BorderEquiv (U0 : Set U) (T0 : Set T) Q0 (eU '' U0) (eT '' T0) {q | q ∘ eU ∈ Q0} :=
    { unknown := eU
      rhs := eT
      mem_unknown := fun u => eU.injective.mem_set_image
      mem_rhs := fun w => eT.injective.mem_set_image
      mem_form := fun q => by simp [Function.comp_def] }
  have hpush : ∀ b : Border U T, C.push b = b.transport eT eU.symm := fun ⟨m, n, ψ, Q, M⟩ => rfl
  have key := C.transportSign_push (fun _ hw _ hw' => T0.sub_mem hw hw') T0.zero_mem
    (D := D) (D' := fun t u => eT (D t (eU.symm u))) (fun t u => by simp [C]) h
  rw [hpush, hpush] at key
  refine FloerAnalysis.Orientation.transportSign_congr (fun t ht u' hu' => ?_) key
  obtain ⟨u, hu, rfl⟩ := hu'
  simp [hD t ht u hu]

/-- **Equivariance of transported signs.**  Linear equivalences which intertwine two paths of
operators on the admitted unknowns carry transported signs to transported signs. -/
theorem transportSign_map_iff (eU : U ≃ₗ[ℝ] U) (eT : T ≃ₗ[ℝ] T) {D : ℝ → U → T}
    {D' : ℝ → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0, D' t (eU u) = eT (D t u)) {f g : Border U T} {s : ℤ} :
    TransportSign D' (eU '' U0) (eT '' T0) {q | q ∘ eU ∈ Q0} (f.transport eT eU.symm)
      (g.transport eT eU.symm) s ↔ TransportSign D U0 T0 Q0 f g s := by
  refine ⟨fun h => ?_, transportSign_map eU eT hD⟩
  have hD' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0.map eU.toLinearMap,
      D t (eU.symm u) = eT.symm (D' t u) := by
    rintro t ht _ ⟨u, hu, rfl⟩
    simp [hD t ht u hu]
  have key := transportSign_map eU.symm eT.symm (U0 := U0.map eU.toLinearMap)
    (T0 := T0.map eT.toLinearMap) (Q0 := {q | q ∘ eU ∈ Q0}) hD'
    (f := f.transport eT eU.symm) (g := g.transport eT eU.symm) (s := s) (by simpa using h)
  simp [transport_transport_of_leftInverse, Function.comp_def, Set.image_image] at key
  exact key

variable {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}
  {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)} {D' : U' → T'}

/-- **Bracketing.**  A concatenation of three borders has one orientation. -/
theorem relSign_append_assoc (hD : IsLinearMap ℝ fun u : U0 => D u) {a b c : Border U T}
    (h : ((a.append b).append c).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 ((a.append b).append c) (a.append (b.append c)) = 1 := by
  refine (FloerAnalysis.Orientation.relSign_append_assoc hD ?_).2
  obtain ⟨m, n, ψ, Q, M⟩ := a
  obtain ⟨m', n', φ, P, N⟩ := b
  obtain ⟨m'', n'', χ, O, K⟩ := c
  refine FloerAnalysis.Orientation.isFraming_reindex
    (g := (Border.append (Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', φ, P, N⟩) ⟨m'', n'', χ, O, K⟩))
    (finCongr (Nat.add_assoc m m' m'').symm)
    (finCongr (Nat.add_assoc n n' n'').symm) (fun j => ?_) (fun u i => ?_) (fun i j => ?_) h
  · change Fin (m + (m' + m'')) at j
    show Fin.append ψ (Fin.append φ χ) j = Fin.append (Fin.append ψ φ) χ _
    rw [Fin.append_assoc]
    rfl
  · change Fin (n + (n' + n'')) at i
    show Fin.append (Q u) (Fin.append (P u) (O u)) i = Fin.append (Fin.append (Q u) (P u)) (O u) _
    rw [Fin.append_assoc]
    rfl
  · exact (FloerAnalysis.Orientation.blockDiagonal_assoc M N K (Nat.add_assoc n n' n'')
      (Nat.add_assoc m m' m'') (Fin.cast (Nat.add_assoc n n' n'').symm i)
      (Fin.cast (Nat.add_assoc m m' m'').symm j)).symm

/-- **The sign of an exchange.**  Exchanging two borders gives the sign of exchanging their
unknowns and their equations. -/
theorem relSign_append_comm (hD : IsLinearMap ℝ fun u : U0 => D u) {a b : Border U T}
    (h : (a.append b).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (a.append b) (b.append a) =
      (-1) ^ (a.m * b.m + a.n * b.n) := by
  rw [relSign_comm hD, (FloerAnalysis.Orientation.relSign_append_comm hD h).2,
    mul_comm b.m, mul_comm b.n]

section Product

variable {μ ν μ' ν' : ℕ} {ψ ψg : Fin μ → T} {Q Qg : U → Fin ν → ℝ}
  {A Ag : Matrix (Fin ν) (Fin μ) ℝ} {φ φg : Fin μ' → T'} {R Rg : U' → Fin ν' → ℝ}
  {B Bg : Matrix (Fin ν') (Fin μ') ℝ}

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] in
/-- The extended map of two borders side by side is the product of their extended maps. -/
theorem extend_append_prod (D : U → T) (D' : U' → T') (u : U) (u' : U') (p : Fin μ → ℝ)
    (p' : Fin μ' → ℝ) :
    Border.extend (fun z : U × U' => (D z.1, D' z.2))
        (Fin.append (fun j => (ψ j, (0 : T'))) fun j => ((0 : T), φ j))
        (fun z => Fin.append (Q z.1) (R z.2))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (A i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (B i₂) j) i)
        ((u, u'), Fin.append p p') =
      (((Border.extend D ψ Q A (u, p)).1, (Border.extend D' φ R B (u', p')).1),
        Fin.append (Border.extend D ψ Q A (u, p)).2 (Border.extend D' φ R B (u', p')).2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · simp [Border.extend, Prod.fst_sum, Fin.sum_univ_add]
  · simp [Border.extend, Prod.snd_sum, Fin.sum_univ_add]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Border.extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Two framings side by side frame the product of the maps. -/
theorem isFraming_append_prod
    (h : Border.IsFraming (⟨μ, ν, ψ, Q, A⟩ : Border U T) D U0 T0 Q0)
    (h' : Border.IsFraming (⟨μ', ν', φ, R, B⟩ : Border U' T') D' U0' T0' Q0') :
    Border.IsFraming (Border.append (⟨μ, ν, fun j => (ψ j, 0), fun z => Q z.1, A⟩ :
        Border (U × U') (T × T')) ⟨μ', ν', fun j => (0, φ j), fun z => R z.2, B⟩)
      (fun z : U × U' => (D z.1, D' z.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
      ((fun q z => q z.1) '' Q0 ∪ (fun q z => q z.2) '' Q0') := by
  refine ⟨fun j => ?_, fun i => ?_, fun z hz w hw => ?_, fun c z hz => ?_, fun w hw y => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Border.append, Border.ψ] using h.1 j
    · simpa [Border.append, Border.ψ] using h'.1 j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact .inl ⟨_, h.2.1 i, by funext z; simp [Border.append, Border.Q]⟩
    · exact .inr ⟨_, h'.2.1 i, by funext z; simp [Border.append, Border.Q]⟩
  · funext i
    show Fin.append (Q (z + w).1) (R (z + w).2) i =
      Fin.append (Q z.1) (R z.2) i + Fin.append (Q w.1) (R w.2) i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q] using congrFun (h.2.2.1 _ hz.1 _ hw.1) i
    · simpa [Border.Q] using congrFun (h'.2.2.1 _ hz.2 _ hw.2) i
  · funext i
    show Fin.append (Q (c • z).1) (R (c • z).2) i = c * Fin.append (Q z.1) (R z.2) i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q] using congrFun (h.2.2.2.1 c _ hz.1) i
    · simpa [Border.Q] using congrFun (h'.2.2.2.1 c _ hz.2) i
  · obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append (m := ν) (n := ν') y₁ y₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
    obtain ⟨⟨u, p⟩, ⟨hu0, he⟩, hu⟩ := h.2.2.2.2 _ hw.1 y₁
    obtain ⟨⟨u', p'⟩, ⟨hu0', he'⟩, hu'⟩ := h'.2.2.2.2 _ hw.2 y₂
    change Border.extend D ψ Q A (u, p) = _ at he
    change Border.extend D' φ R B (u', p') = _ at he'
    refine ⟨((u, u'), Fin.append p p'),
      ⟨⟨hu0, hu0'⟩, (extend_append_prod D D' u u' p p').trans (by rw [he, he']; rfl)⟩, ?_⟩
    rintro ⟨⟨z, z'⟩, x⟩ ⟨⟨hz, hz'⟩, hx⟩
    obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = Fin.append (m := μ) (n := μ') x₁ x₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := x)).symm⟩
    have hx' := (extend_append_prod D D' z z' x₁ x₂).symm.trans hx
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hx'
    obtain ⟨h₁, h₁'⟩ := Prod.ext_iff.1 h₁
    have e := hu (z, x₁) ⟨hz, Prod.ext h₁ (funext fun i => by
      show (Border.extend D ψ Q A (z, x₁)).2 i = y₁ i
      simpa using congrFun h₂ (Fin.castAdd ν' i))⟩
    have e' := hu' (z', x₂) ⟨hz', Prod.ext h₁' (funext fun i => by
      show (Border.extend D' φ R B (z', x₂)).2 i = y₂ i
      simpa using congrFun h₂ (Fin.natAdd ν i))⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    rfl

/-- The solution over a product is the pair of the solutions. -/
theorem solve_append_prod
    (h : Border.IsFraming (⟨μ, ν, ψ, Q, A⟩ : Border U T) D U0 T0 Q0)
    (h' : Border.IsFraming (⟨μ', ν', φ, R, B⟩ : Border U' T') D' U0' T0' Q0')
    {w : T} (hw : w ∈ T0) {w' : T'} (hw' : w' ∈ T0') (y : Fin ν → ℝ) (y' : Fin ν' → ℝ) :
    Border.solve (fun z : U × U' => (D z.1, D' z.2)) (U0.prod U0' : Set (U × U'))
        (Fin.append (fun j => (ψ j, (0 : T'))) fun j => ((0 : T), φ j))
        (fun z => Fin.append (Q z.1) (R z.2))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (A i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (B i₂) j) i)
        ((w, w'), Fin.append y y') =
      (((Border.solve D (U0 : Set U) ψ Q A (w, y)).1,
          (Border.solve D' (U0' : Set U') φ R B (w', y')).1),
        Fin.append (Border.solve D (U0 : Set U) ψ Q A (w, y)).2
          (Border.solve D' (U0' : Set U') φ R B (w', y')).2) := by
  have e₁ := Border.solve_spec (D := D) (U0 := (U0 : Set U)) (ψ := ψ) (Q := Q) (M := A)
    (h.2.2.2.2 w hw y).exists
  have e₂ := Border.solve_spec (D := D') (U0 := (U0' : Set U')) (ψ := φ) (Q := R) (M := B)
    (h'.2.2.2.2 w' hw' y').exists
  exact Border.solve_eq ((isFraming_append_prod h h').2.2.2.2 (w, w') ⟨hw, hw'⟩ _)
    ⟨⟨e₁.1, e₂.1⟩, (extend_append_prod D D' _ _ _ _).trans (by rw [e₁.2, e₂.2]; rfl)⟩

/-- The determinant that compares two products of framings is the product of the determinants. -/
theorem det_compMatrix_append_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u)
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, A⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψg, Qg, Ag⟩ : Border U T) D U0 T0 Q0)
    (hf' : Border.IsFraming (⟨μ', ν', φ, R, B⟩ : Border U' T') D' U0' T0' Q0')
    (hg' : Border.IsFraming (⟨μ', ν', φg, Rg, Bg⟩ : Border U' T') D' U0' T0' Q0') :
    (Border.compMatrix (fun z : U × U' => (D z.1, D' z.2)) (U0.prod U0' : Set (U × U'))
        (Fin.append (fun j => (ψ j, (0 : T'))) fun j => ((0 : T), φ j))
        (Fin.append (fun j => (ψg j, (0 : T'))) fun j => ((0 : T), φg j))
        (fun z => Fin.append (Q z.1) (R z.2)) (fun z => Fin.append (Qg z.1) (Rg z.2))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (A i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (B i₂) j) i)
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (Ag i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (Bg i₂) j) i)).det =
      (Border.compMatrix D (U0 : Set U) ψ ψg Q Qg A Ag).det *
        (Border.compMatrix D' (U0' : Set U') φ φg R Rg B Bg).det := by
  have h0 : Border.solve D (U0 : Set U) ψg Qg Ag 0 = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : Qg 0 = 0 := hg.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have h0' : Border.solve D' (U0' : Set U') φg Rg Bg 0 = 0 := by
    refine Border.solve_eq (hg'.2.2.2.2 0 T0'.zero_mem 0) ⟨U0'.zero_mem, ?_⟩
    have hq : Rg 0 = 0 := hg'.Q_zero U0'.zero_mem
    have hD0 : D' 0 = 0 := hD'.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have hQ : Q 0 = 0 := hf.Q_zero U0.zero_mem
  have hR : R 0 = 0 := hf'.Q_zero U0'.zero_mem
  have hQg : Qg 0 = 0 := hg.Q_zero U0.zero_mem
  have hRg : Rg 0 = 0 := hg'.Q_zero U0'.zero_mem
  have e1 : ∀ i : Fin ν, (Pi.single (Fin.castAdd ν' i) 1 : Fin (ν + ν') → ℝ) =
      Fin.append (Pi.single i 1) 0 := fun i => by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  have e2 : ∀ i : Fin ν', (Pi.single (Fin.natAdd ν i) 1 : Fin (ν + ν') → ℝ) =
      Fin.append 0 (Pi.single i 1) := fun i => by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  have e0 : (0 : Fin (ν + ν') → ℝ) = Fin.append 0 0 := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
  have sc := fun j => solve_append_prod hg hg' (T0.sub_mem (hf.1 j) (hg.1 j)) T0'.zero_mem 0 0
  have sc' := fun j => solve_append_prod hg hg' T0.zero_mem (T0'.sub_mem (hf'.1 j) (hg'.1 j)) 0 0
  have se := fun i => solve_append_prod hg hg' T0.zero_mem T0'.zero_mem (Pi.single i 1) 0
  have se' := fun i => solve_append_prod hg hg' T0.zero_mem T0'.zero_mem 0 (Pi.single i 1)
  simp only [Border.ψ, ← e0, ← e1, ← e2, Prod.mk_zero_zero, h0, h0', Prod.fst_zero,
    Prod.snd_zero, Submodule.prod_coe] at sc sc' se se'
  let e : (Fin μ ⊕ Fin ν) ⊕ (Fin μ' ⊕ Fin ν') ≃ Fin (μ + μ') ⊕ Fin (ν + ν') :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  rw [← Matrix.det_submatrix_equiv_self e,
    ← Matrix.det_fromBlocks_zero₂₁ _ (0 : Matrix (Fin μ ⊕ Fin ν) (Fin μ' ⊕ Fin ν') ℝ)]
  refine congrArg Matrix.det (Matrix.ext ?_)
  rintro ((lj | li) | (lj | li)) ((kj | ki) | (kj | ki))
  all_goals
    simp [e, Border.compMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply,
      Fin.ext_iff, sc, se, sc', se', hQ, hR, hQg, hRg] <;>
      omega

end Product

/-- **The sign of a product.**  Framings of two maps, side by side, frame their product, and
their relative sign is the product of the relative signs. -/
theorem relSign_append_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {f g : Border U T} {f' g' : Border U' T'}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') (hg' : g'.IsFraming D' U0' T0' Q0')
    (hm : f.m = g.m) (hm' : f'.m = g'.m) :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
      ((fun q p => q p.1) '' Q0 ∪ (fun q p => q p.2) '' Q0')
      (Border.append ⟨f.m, f.n, fun j => (f.ψ j, 0), fun p => f.Q p.1, f.M⟩
        ⟨f'.m, f'.n, fun j => (0, f'.ψ j), fun p => f'.Q p.2, f'.M⟩)
      (Border.append ⟨g.m, g.n, fun j => (g.ψ j, 0), fun p => g.Q p.1, g.M⟩
        ⟨g'.m, g'.n, fun j => (0, g'.ψ j), fun p => g'.Q p.2, g'.M⟩) =
      relSign D (U0 : Set U) T0 Q0 f g * relSign D' (U0' : Set U') T0' Q0' f' g' := by
  have hn := hf.index_eq hD hg
  have hn' := hf'.index_eq hD' hg'
  obtain ⟨μ, ν, ψ, Q, M⟩ := f
  obtain ⟨μg, νg, ψg, Qg, Mg⟩ := g
  obtain ⟨μ', ν', φ, R, N⟩ := f'
  obtain ⟨μg', νg', φg, Rg, Ng⟩ := g'
  change μ = μg at hm
  change μ' = μg' at hm'
  change ν + μg = νg + μ at hn
  change ν' + μg' = νg' + μ' at hn'
  subst hm hm'
  obtain rfl : ν = νg := by omega
  obtain rfl : ν' = νg' := by omega
  have hlin : IsLinearMap ℝ fun p : (U0.prod U0' : Submodule ℝ (U × U')) =>
      (D (p : U × U').1, D' (p : U × U').2) := by
    refine ⟨fun p q => ?_, fun c p => ?_⟩
    · exact Prod.ext (hD.map_add ⟨_, p.2.1⟩ ⟨_, q.2.1⟩) (hD'.map_add ⟨_, p.2.2⟩ ⟨_, q.2.2⟩)
    · exact Prod.ext (hD.map_smul c ⟨_, p.2.1⟩) (hD'.map_smul c ⟨_, p.2.2⟩)
  refine (FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hlin (isFraming_append_prod hf hf')
    (isFraming_append_prod hg hg')).trans ?_
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD hf hg,
    FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD' hf' hg', ← SignType.coe_mul,
    ← sign_mul]
  exact congrArg (fun x : ℝ => (SignType.sign x : ℤ))
    (det_compMatrix_append_prod hD hD' hf hg hf' hg')

end FarTopology.InstantonClosed
