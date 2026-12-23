/-
Tangles whose ends get other labels.
-/
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# Other labels on the ends of a tangle

A map of labels `f : L → L'` gives the ends of a tangle labels in `L'`.  This respects isotopies,
products and the Kauffman relations, so it gives a map of skein algebras.

## Main definitions

* `Links5.relabelTangle f T`: the tangle `T` with the labels which `f` gives.
* `Links5.relabelSkein f`: the map of skein algebras.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Links5

section Tangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L L' : Type*} (f : L → L')

omit [TopologicalSpace S] in
/-- The ends with a new label are those with the old labels which give it. -/
theorem bandEnds_comp {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L) (l' : L') :
    bandEnds a (fun j b => f (σ j b)) l' = ⋃ l ∈ f ⁻¹' {l'}, bandEnds a σ l := by
  ext p
  simp only [bandEnds, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨j, s, hs, ⟨h, e⟩ | ⟨h, e⟩⟩
    exacts [⟨_, h, j, s, hs, .inl ⟨rfl, e⟩⟩, ⟨_, h, j, s, hs, .inr ⟨rfl, e⟩⟩]
  · rintro ⟨_, h, j, s, hs, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
    exacts [⟨j, s, hs, .inl ⟨h, e⟩⟩, ⟨j, s, hs, .inr ⟨h, e⟩⟩]

/-- The tangle `T` with the labels which `f` gives to its ends. -/
def relabelTangle (T : StatedTangle I X L) : StatedTangle I X L' :=
  ⟨(T.1.1, fun l' => ⋃ l ∈ f ⁻¹' {l'}, T.1.2 l), by
    obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
    exact ⟨n, m, c, a, fun j b => f (σ j b), h, hB, funext fun l' => by rw [he, bandEnds_comp]⟩⟩

variable {f} in
/-- The new labels from the labels of the bands. -/
theorem relabelTangle_val {T : StatedTangle I X L} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (h : T.1 = (bandSystemSet c a, bandEnds a σ)) :
    (relabelTangle f T).1 = (bandSystemSet c a, bandEnds a fun j b => f (σ j b)) :=
  (congrArg (fun q : Set (S × ℝ) × (L → Set (S × ℝ)) => (q.1, fun l' => ⋃ l ∈ f ⁻¹' {l'}, q.2 l))
    h).trans (Prod.ext rfl (funext fun l' => (bandEnds_comp f a σ l').symm))

/-- New labels of new labels. -/
theorem relabelTangle_relabelTangle {L'' : Type*} (g : L' → L'') (T : StatedTangle I X L) :
    relabelTangle g (relabelTangle f T) = relabelTangle (g ∘ f) T := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  exact Subtype.ext ((relabelTangle_val (relabelTangle_val (Prod.ext hB he))).trans
    (relabelTangle_val (f := g ∘ f) (Prod.ext hB he)).symm)

/-- The old labels. -/
theorem relabelTangle_id (T : StatedTangle I X L) : relabelTangle id T = T := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  exact Subtype.ext ((relabelTangle_val (Prod.ext hB he)).trans (Prod.ext hB he).symm)

/-- Isotopic tangles stay isotopic with new labels. -/
theorem isotopicB_relabelTangle {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    (relabelTangle f T).IsotopicB (relabelTangle f T') := by
  obtain ⟨n, m, c, a, σ, hd, hp, h0, h1⟩ := h
  exact ⟨n, m, c, a, fun j b => f (σ j b), hd, hp, relabelTangle_val h0, relabelTangle_val h1⟩

/-- New labels of the isotopy classes of tangles. -/
def relabelClass : StatedTangle.Class I X L →* StatedTangle.Class I X L' where
  toFun := Quot.map (relabelTangle f) fun _ _ => isotopicB_relabelTangle f
  map_one' := congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (funext fun l' => by
    simp [relabelTangle, StatedTangle.empty])))
  map_mul' x y := by
    induction x using Quot.ind with | _ T =>
    induction y using Quot.ind with | _ T' =>
    refine congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (funext fun l' => ?_)))
    simp only [relabelTangle, StatedTangle.stack, iUnion_union_distrib, image_iUnion]

end Tangles

section Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {X : Set S} {L L' : Type*} {R : Type*} [CommRing R] {A : Rˣ}

/-- New labels keep the Kauffman relations. -/
theorem map_relSubmodule_le (f : L → L') : TangleSkein.relSubmodule o X L R A ≤
    (TangleSkein.relSubmodule o X L' R A).comap (Finsupp.lmapDomain R R (relabelClass f)) := by
  set e : (StatedTangle.Class I X L →₀ R) →ₗ[R] StatedTangle.Class I X L' →₀ R :=
    Finsupp.lmapDomain R R (relabelClass f)
  have hmk (T : StatedTangle I X L) :
      e (Finsupp.single (Quot.mk _ T) 1) = Finsupp.single (Quot.mk _ (relabelTangle f T)) 1 :=
    Finsupp.mapDomain_single
  have hsub : ∀ {x y z x' y' z'}, e x = x' → e y = y' → e z = z' → ∀ r s : R,
      e (x - r • y - s • z) = x' - r • y' - s • z' := by
    rintro x y z _ _ _ rfl rfl rfl r s
    simp only [map_sub, map_smul]
  have hadd : ∀ {x y x' y'}, e x = x' → e y = y' → ∀ r : R, e (x + r • y) = x' + r • y' := by
    rintro x y _ _ rfl rfl r
    simp only [map_add, map_smul]
  refine Submodule.span_le.2 ?_
  rintro _ (⟨Tp, TA, TB, ⟨φ, hφ, hs, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩ |
    ⟨T, T', ⟨φ, hφ, h1, h2, h3⟩, rfl⟩)
  · exact Submodule.subset_span (Or.inl ⟨relabelTangle f Tp, relabelTangle f TA, relabelTangle f TB,
      ⟨φ, hφ, hs, h1, h2, h3, h4, h5, congrArg (fun q l' => ⋃ l ∈ f ⁻¹' {l'}, q l) h6,
        congrArg (fun q l' => ⋃ l ∈ f ⁻¹' {l'}, q l) h7⟩, hsub (hmk Tp) (hmk TA) (hmk TB) _ _⟩)
  · exact Submodule.subset_span (Or.inr ⟨relabelTangle f T, relabelTangle f T',
      ⟨φ, hφ, h1, h2, congrArg (fun q l' => ⋃ l ∈ f ⁻¹' {l'}, q l) h3⟩, hadd (hmk T') (hmk T) _⟩)

/-- New labels, as a linear map of skein modules. -/
def relabelLinear (f : L → L') : TangleSkein o X L R A →ₗ[R] TangleSkein o X L' R A :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (relabelClass f)) (map_relSubmodule_le f)

/-- New labels on the class of a tangle. -/
theorem relabelLinear_mk (f : L → L') (T : StatedTangle I X L) :
    relabelLinear f (TangleSkein.mk o X L R A T) = TangleSkein.mk o X L' R A (relabelTangle f T) :=
  congrArg Submodule.Quotient.mk (Finsupp.mapDomain_single (f := relabelClass f))

/-- New labels, as a map of skein algebras. -/
def relabelSkein (f : L → L') : TangleSkein o X L R A →ₐ[R] TangleSkein o X L' R A :=
  AlgHom.ofLinearMap (relabelLinear f)
    ((relabelLinear_mk f _).trans (congrArg (Submodule.Quotient.mk <| Finsupp.single · 1)
      (map_one (relabelClass f))))
    fun x y => by
      induction x using TangleSkein.induction_on with
      | hmk T =>
        induction y using TangleSkein.induction_on with
        | hmk T' =>
          rw [TangleSkein.mk_mul_mk, relabelLinear_mk, relabelLinear_mk, relabelLinear_mk,
            TangleSkein.mk_mul_mk]
          exact congrArg (Submodule.Quotient.mk <| Finsupp.single · 1)
            ((relabelClass f).map_mul (Quot.mk _ T) (Quot.mk _ T'))
        | hzero => simp
        | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
        | hsmul c x hx => simp only [mul_smul_comm, map_smul, hx]
      | hzero => simp
      | hadd x y hx hy => simp only [add_mul, map_add, hx, hy]
      | hsmul c x hx => simp only [smul_mul_assoc, map_smul, hx]

/-- New labels on the class of a tangle. -/
theorem relabelSkein_mk (f : L → L') (T : StatedTangle I X L) :
    relabelSkein f (TangleSkein.mk o X L R A T) = TangleSkein.mk o X L' R A (relabelTangle f T) :=
  relabelLinear_mk f T

/-- New labels of new labels. -/
theorem relabelSkein_relabelSkein {L'' : Type*} (f : L → L') (g : L' → L'')
    (x : TangleSkein o X L R A) : relabelSkein g (relabelSkein f x) = relabelSkein (g ∘ f) x :=
  DFunLike.congr_fun (TangleSkein.algHom_ext o X L R A
    (f := (relabelSkein g).comp (relabelSkein f)) (g := relabelSkein (g ∘ f)) fun T => by
      rw [AlgHom.comp_apply, relabelSkein_mk, relabelSkein_mk, relabelSkein_mk,
        relabelTangle_relabelTangle]) x

/-- The old labels. -/
theorem relabelSkein_id (x : TangleSkein o X L R A) : relabelSkein id x = x :=
  DFunLike.congr_fun (TangleSkein.algHom_ext o X L R A (f := relabelSkein id) (g := .id R _)
    fun T => (relabelSkein_mk id T).trans (congrArg _ (relabelTangle_id T))) x

end Skein

end Links5
