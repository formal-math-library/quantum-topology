import Canon.Lemmas.Supergeometry.OddSymplecticManifold

/-!
# Linear hedgehog fibrations

## Main definitions

* `Supermanifold.linearHom A B`: the linear map of superdomains with the matrices `A` and `B`.

## Main results

* `Supermanifold.OddSymplecticManifold.isHedgehogFibration_linearHom`: a linear map that identifies
  a superdomain with a product is a hedgehog fibration.
* `Supermanifold.OddSymplecticManifold.IsHedgehogFibration.sum_mul`: a linear hedgehog fibration
  preserves the brackets of the coordinates.
-/

open TopologicalSpace

noncomputable section

namespace Supermanifold

section

variable {p q p' q' : ℕ} (A : Fin p' → Fin p → ℝ) (B : Fin q' → Fin q → ℝ)

/-- The linear map of superdomains with the matrices `A` and `B`. -/
def linearHom : Hom (superDomain p q ⊤) (superDomain p' q' ⊤) :=
  toDomain (fun j => ∑ i, A j i • evenCoordinate i) (fun j => ∑ i, B j i • oddCoordinate i)
    (fun j => by simp only [map_sum, map_smul, parity_evenCoordinate])
    (fun j => by
      simp only [map_sum, map_smul, parity_oddCoordinate, smul_neg, Finset.sum_neg_distrib])
    fun y => ⟨WithLp.toLp 2 fun j =>
      (superDomain p q ⊤).evalAt y (∑ i, A j i • evenCoordinate i), trivial, fun _ => rfl⟩

variable {A B}

theorem onGlobal_linearHom_even (j : Fin p') :
    (linearHom A B).onGlobal (evenCoordinate j) = ∑ i, A j i • evenCoordinate i :=
  toDomain_evenCoordinate _ _ _ _ _ j

theorem onGlobal_linearHom_odd (j : Fin q') :
    (linearHom A B).onGlobal (oddCoordinate j) = ∑ i, B j i • oddCoordinate i :=
  toDomain_oddCoordinate _ _ _ _ _ j

variable {T : Supermanifold.{0}}

theorem onGlobal_linearHom_comp_even (k : Hom T (superDomain p q ⊤)) (j : Fin p') :
    ((linearHom A B).comp k).onGlobal (evenCoordinate j) =
      ∑ i, A j i • k.onGlobal (evenCoordinate i) := by
  rw [onGlobal_comp, onGlobal_linearHom_even, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem onGlobal_linearHom_comp_odd (k : Hom T (superDomain p q ⊤)) (j : Fin q') :
    ((linearHom A B).comp k).onGlobal (oddCoordinate j) =
      ∑ i, B j i • k.onGlobal (oddCoordinate i) := by
  rw [onGlobal_comp, onGlobal_linearHom_odd, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem parity_onGlobal_evenCoordinate (k : Hom T (superDomain p q ⊤)) (i : Fin p) :
    (T.functions ⊤).parity (k.onGlobal (evenCoordinate i)) = k.onGlobal (evenCoordinate i) := by
  rw [← k.onGlobal.map_parity, parity_evenCoordinate]

theorem parity_onGlobal_oddCoordinate (k : Hom T (superDomain p q ⊤)) (i : Fin q) :
    (T.functions ⊤).parity (k.onGlobal (oddCoordinate i)) = -k.onGlobal (oddCoordinate i) := by
  rw [← k.onGlobal.map_parity, parity_oddCoordinate, map_neg]

theorem linearHom_apply (y : (⊤ : Opens (EuclideanSpace ℝ (Fin p)))) (j : Fin p') :
    (linearHom A B y).1 j = ∑ i, A j i * y.1 i := by
  refine (toDomain_apply (T := superDomain p q ⊤) _ _ _ _ _ y j).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg _ (evalAt_evenCoordinate (V := ⊤) ⟨y, trivial⟩ i)

variable {V : Opens (superDomain p' q' ⊤).space} {U : Opens (superDomain p q ⊤).space}
  (hU : U ≤ V.comap (linearHom A B).toContinuousMap)

/-- The pullback along a linear map of functions on the open set `V` to functions on `U`. -/
def linearPullback :
    grassmannFunctions p' q' (openImage V) →ₐ[ℝ] grassmannFunctions p q (openImage U) :=
  ((superDomain p q ⊤).restrict hU).toAlgHom.comp ((linearHom A B).pullback V).toAlgHom

theorem gradeInvolution_linearPullback (a : grassmannFunctions p' q' (openImage V)) :
    gradeInvolution (linearPullback hU a) = linearPullback hU (gradeInvolution a) :=
  congrArg ((superDomain p q ⊤).restrict hU) (((linearHom A B).pullback V).map_parity a).symm

theorem linearPullback_coordinate (j : Fin p') :
    linearPullback hU (ofSmooth q' (coordinate j)) = ∑ i, A j i • ofSmooth q (coordinate i) := by
  have := congrArg ((superDomain p q ⊤).restrict hU)
    (restrict_onGlobal (linearHom A B) (U := V) (evenCoordinate j)).symm
  rw [onGlobal_linearHom_even, map_sum, map_sum] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_smul]
  rfl

theorem linearPullback_generator (j : Fin q') :
    linearPullback hU (ofGrassmann _ (ExteriorAlgebra.ι ℝ (Pi.single j 1))) =
      ∑ i, B j i • ofGrassmann _ (ExteriorAlgebra.ι ℝ (Pi.single i 1)) := by
  have := congrArg ((superDomain p q ⊤).restrict hU)
    (restrict_onGlobal (linearHom A B) (U := V) (oddCoordinate j)).symm
  rw [onGlobal_linearHom_odd, map_sum, map_sum] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_smul]
  rfl

theorem exists_linearPullback_apply : ∃ c : openImage U → openImage V, ∀ i y,
    ExteriorAlgebra.algebraMapInv ((linearPullback hU (ofSmooth q' (coordinate i))).1 y) =
      (c y).1 i := by
  refine ⟨fun y => ⟨(linearHom A B ⟨y.1, trivial⟩).1, _, ?_, rfl⟩, fun i y => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := y.2
    obtain rfl : z = ⟨y.1, trivial⟩ := Subtype.ext hzy
    exact hU hz
  · rw [linearPullback_coordinate, linearHom_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (map_smul (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin q → ℝ)) (A i j)
      (algebraMap ℝ _ (y.1 j))).trans ?_
    rw [AlgHom.commutes]
    rfl

end

namespace OddSymplecticManifold

variable {m m' n : ℕ} {A B : Fin m' → Fin m → ℝ} {A' B' : Fin n → Fin m → ℝ} {d : Fin m → ℤ}
  {hd : ∀ i, Even (d i)} {d' : Fin m' → ℤ} {hd' : ∀ i, Even (d' i)}

/-- A linear map that preserves the degrees and the brackets of the coordinates preserves all
degrees and brackets. -/
theorem isPoisson_linearHom (h : ∀ j k, ∑ i, A j i * B k i = if j = k then 1 else 0)
    (hA : ∀ j i, A j i ≠ 0 → d i = d' j) (hB : ∀ j i, B j i ≠ 0 → d i = d' j)
    (U : Opens (superDomain m m ⊤).space) :
    IsPoisson (Y := darboux d hd) (F := darboux d' hd')
      ((linearHom A B).comp ((superDomain m m ⊤).incl U)) := by
  have hle : ∀ V : Opens (superDomain m m ⊤).space,
      subImage (V.comap ((superDomain m m ⊤).incl U).toContinuousMap) ≤ V :=
    fun V => Set.image_subset_iff.2 subset_rfl
  refine ⟨fun V a => ?_, fun V a b => ?_⟩ <;> obtain ⟨c, hc⟩ := exists_linearPullback_apply (hle _)
  · exact (map_eulerField hc (linearPullback_coordinate _) (linearPullback_generator _)
      (gradeInvolution_linearPullback _) hA hB a).symm
  · exact (map_antibracket hc (linearPullback_coordinate _) (linearPullback_generator _)
      (gradeInvolution_linearPullback _) h a b).symm

theorem sum_smul_sum_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (a : Fin m → ℝ)
    (b : Fin n → Fin m → ℝ) (u : Fin n → M) :
    ∑ i, a i • ∑ j, b j i • u j = ∑ j, (∑ i, a i * b j i) • u j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- A map to a superdomain is given by its composites with two linear maps that identify the
superdomain with a product. -/
theorem existsUnique_linearHom_comp (h₁ : ∀ j k, ∑ i, A j i * B k i = if j = k then 1 else 0)
    (h₂ : ∀ j k, ∑ i, A' j i * B' k i = if j = k then 1 else 0)
    (h₃ : ∀ j k, ∑ i, A j i * B' k i = 0) (h₄ : ∀ j k, ∑ i, B j i * A' k i = 0)
    (h₅ : ∀ i k, ∑ j, A j i * B j k + ∑ j, A' j i * B' j k = if i = k then 1 else 0)
    (T : Supermanifold.{0}) (f : Hom T (superDomain m' m' ⊤)) (g : Hom T (superDomain n n ⊤)) :
    ∃! k : Hom T (superDomain m m ⊤),
      (linearHom A B).comp k = f ∧ (linearHom A' B').comp k = g := by
  have h₁' : ∀ j k, ∑ i, B j i * A k i = if j = k then 1 else 0 := fun j k => by
    simp only [mul_comm (B j _), h₁, eq_comm]
  have h₂' : ∀ j k, ∑ i, B' j i * A' k i = if j = k then 1 else 0 := fun j k => by
    simp only [mul_comm (B' j _), h₂, eq_comm]
  have h₃' : ∀ j k, ∑ i, B' j i * A k i = 0 := fun j k => by simp only [mul_comm (B' j _), h₃]
  have h₄' : ∀ j k, ∑ i, A' j i * B k i = 0 := fun j k => by simp only [mul_comm (A' j _), h₄]
  let X : Fin m → T.functions ⊤ := fun i => ∑ j, B j i • f.onGlobal (evenCoordinate j) +
    ∑ j, B' j i • g.onGlobal (evenCoordinate j)
  let Θ : Fin m → T.functions ⊤ := fun i => ∑ j, A j i • f.onGlobal (oddCoordinate j) +
    ∑ j, A' j i • g.onGlobal (oddCoordinate j)
  let k : Hom T (superDomain m m ⊤) := toDomain X Θ
    (fun i => by simp only [X, map_add, map_sum, map_smul, parity_onGlobal_evenCoordinate])
    (fun i => by simp only [Θ, map_add, map_sum, map_smul, parity_onGlobal_oddCoordinate, smul_neg,
      Finset.sum_neg_distrib, neg_add])
    fun y => ⟨WithLp.toLp 2 fun i => T.evalAt y (X i), trivial, fun _ => rfl⟩
  have hk : ∀ i, k.onGlobal (evenCoordinate i) = X i := fun i => toDomain_evenCoordinate _ _ _ _ _ i
  have hk' : ∀ i, k.onGlobal (oddCoordinate i) = Θ i := fun i => toDomain_oddCoordinate _ _ _ _ _ i
  refine ⟨k, ⟨hom_ext_coordinates (fun j => ?_) fun j => ?_, hom_ext_coordinates (fun j => ?_)
    fun j => ?_⟩, fun k' h => hom_ext_coordinates (fun i => ?_) fun i => ?_⟩
  · simp only [onGlobal_linearHom_comp_even, hk, X, smul_add, Finset.sum_add_distrib,
      sum_smul_sum_smul, h₁, h₃]
    simp
  · simp only [onGlobal_linearHom_comp_odd, hk', Θ, smul_add, Finset.sum_add_distrib,
      sum_smul_sum_smul, h₁', h₄]
    simp
  · simp only [onGlobal_linearHom_comp_even, hk, X, smul_add, Finset.sum_add_distrib,
      sum_smul_sum_smul, h₂, h₄']
    simp
  · simp only [onGlobal_linearHom_comp_odd, hk', Θ, smul_add, Finset.sum_add_distrib,
      sum_smul_sum_smul, h₂', h₃']
    simp
  · have := fun k => (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => mul_comm (B j i) (A j k))
      (Finset.sum_congr rfl fun j _ => mul_comm (B' j i) (A' j k))).trans (h₅ k i)
    simp only [hk, X, ← h.1, ← h.2, onGlobal_linearHom_comp_even, sum_smul_sum_smul _
      (fun k j => A j k), sum_smul_sum_smul _ (fun k j => A' j k), ← Finset.sum_add_distrib,
      ← add_smul, this]
    simp
  · simp only [hk', Θ, ← h.1, ← h.2, onGlobal_linearHom_comp_odd, sum_smul_sum_smul _
      (fun k j => B j k), sum_smul_sum_smul _ (fun k j => B' j k), ← Finset.sum_add_distrib,
      ← add_smul, h₅]
    simp

/-- The brackets of the pullbacks along two linear maps vanish if those of the coordinates do. -/
theorem bracket_linearPullback (h : ∀ j k, ∑ i, A j i * B' k i = 0)
    (h' : ∀ j k, ∑ i, B j i * A' k i = 0) {U : Opens (superDomain m m ⊤).space}
    {V : Opens (superDomain m' m' ⊤).space} {V' : Opens (superDomain n n ⊤).space}
    (hU : U ≤ V.comap (linearHom A B).toContinuousMap)
    (hU' : U ≤ V'.comap (linearHom A' B').toContinuousMap)
    (a : grassmannFunctions m' m' (openImage V)) (b : grassmannFunctions n n (openImage V')) :
    antibracket (linearPullback hU a) (linearPullback hU' b) = 0 := by
  obtain ⟨c, hc⟩ := exists_linearPullback_apply hU
  obtain ⟨c', hc'⟩ := exists_linearPullback_apply hU'
  rw [antibracket_map hc (linearPullback_coordinate _) (linearPullback_generator _)
      (gradeInvolution_linearPullback _) hc' (linearPullback_coordinate _)
      (linearPullback_generator _) (gradeInvolution_linearPullback _)]
  simp [h, h']

/-- The inclusion of an open part preserves degrees and brackets. -/
theorem isPoisson_incl {F : OddSymplecticManifold} (U : Opens F.space.space) :
    IsPoisson (F.space.incl U) :=
  ⟨fun _ _ => F.restrict_euler _ _, fun _ _ _ => F.restrict_bracket _ _ _⟩

/-- A superdomain with one more even coordinate is the product with a line. -/
theorem existsUnique_linearHom_castSucc (T : Supermanifold.{0}) (r : T.functions ⊤)
    (k : Hom T (superDomain m m ⊤)) (hr : (T.functions ⊤).parity r = r) :
    ∃! h : Hom T (superDomain (m + 1) m ⊤), h.onGlobal (evenCoordinate (Fin.last m)) = r ∧
      (linearHom (fun j i => if i = Fin.castSucc j then 1 else 0) fun j i =>
        if i = j then 1 else 0).comp h = k := by
  let X : Fin (m + 1) → T.functions ⊤ := Fin.snoc (fun j => k.onGlobal (evenCoordinate j)) r
  have hX : ∀ j : Fin m, X j.castSucc = k.onGlobal (evenCoordinate j) :=
    fun j => Fin.snoc_castSucc _ _ _
  have hX' : X (Fin.last m) = r := Fin.snoc_last _ _
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := existsUnique_hom (W := ⊤) T X (fun j => k.onGlobal (oddCoordinate j))
    (Fin.lastCases (hX'.symm ▸ hr) fun j => by rw [hX, parity_onGlobal_evenCoordinate])
    (parity_onGlobal_oddCoordinate k) fun y =>
      ⟨WithLp.toLp 2 fun i => T.evalAt y (X i), trivial, fun _ => rfl⟩
  refine ⟨h, ⟨(h₁ _).trans hX', hom_ext_coordinates (fun j => ?_) fun j => ?_⟩,
    fun h' hh => hu h' ⟨Fin.lastCases (hh.1.trans hX'.symm) fun j => ?_, fun j => ?_⟩⟩
  · rw [onGlobal_linearHom_comp_even]
    simp [h₁, hX]
  · rw [onGlobal_linearHom_comp_odd]
    simp [h₂]
  · rw [← hh.2, onGlobal_linearHom_comp_odd]
    simp
  · rw [hX, ← hh.2, onGlobal_linearHom_comp_even]
    simp

/-- The identity is connected to itself. -/
theorem isIsotopicToId_id : IsIsotopicToId (F := darboux d hd) (.id _) :=
  ⟨superDomain (m + 1) m ⊤, evenCoordinate (Fin.last m), _, _, parity_evenCoordinate _,
    existsUnique_linearHom_castSucc, fun _ _ _ hi =>
      ⟨hi ▸ ⟨isPoisson_incl _, .id _, rfl, rfl⟩, fun _ => hi, fun _ => hi⟩⟩

/-- A linear map that preserves brackets near a point preserves those of the coordinates. -/
theorem sum_mul_of_isPoisson {U : Opens (superDomain m m ⊤).space} {y : (superDomain m m ⊤).space}
    (hy : y ∈ U) (h : IsPoisson (Y := darboux d hd) (F := darboux d' hd')
      ((linearHom A B).comp ((superDomain m m ⊤).incl U))) (j k : Fin m') :
    ∑ i, A j i * B k i = if j = k then 1 else 0 := by
  have hle : subImage (Opens.comap ((superDomain m m ⊤).incl U).toContinuousMap ⊤) ≤
    (⊤ : Opens (superDomain m' m' ⊤).space).comap (linearHom A B).toContinuousMap := le_top
  exact sum_mul_of_map_antibracket (linearPullback_coordinate hle) (linearPullback_generator hle)
    (fun a b => (h.2 ⊤ a b).symm) ⟨y.1, y, ⟨⟨y, hy⟩, trivial, rfl⟩, rfl⟩ j k

/-- A linear map that identifies a superdomain with a product is a hedgehog fibration. -/
theorem isHedgehogFibration_linearHom {d'' : Fin n → ℤ} (hd'' : ∀ i, Even (d'' i))
    (h₁ : ∀ j k, ∑ i, A j i * B k i = if j = k then 1 else 0)
    (h₂ : ∀ j k, ∑ i, A' j i * B' k i = if j = k then 1 else 0)
    (h₃ : ∀ j k, ∑ i, A j i * B' k i = 0) (h₄ : ∀ j k, ∑ i, B j i * A' k i = 0)
    (h₅ : ∀ i k, ∑ j, A j i * B j k + ∑ j, A' j i * B' j k = if i = k then 1 else 0)
    (hA : ∀ j i, A j i ≠ 0 → d i = d' j) (hB : ∀ j i, B j i ≠ 0 → d i = d' j)
    (hA' : ∀ j i, A' j i ≠ 0 → d i = d'' j) (hB' : ∀ j i, B' j i ≠ 0 → d i = d'' j) :
    IsHedgehogFibration (Y := darboux d hd) (Y' := darboux d' hd') (linearHom A B) := by
  refine ⟨fun y => ?_, darboux d'' hd'', fun V =>
    {(linearHom A' B').comp ((superDomain m m ⊤).incl _)}, fun y => ⟨⊤, trivial, _, rfl⟩, ?_, ?_⟩
  · refine ⟨(⟨WithLp.toLp 2 fun i => ∑ k, B k i * y.1 k, trivial⟩ :
      (⊤ : Opens (EuclideanSpace ℝ (Fin m)))), Subtype.ext (PiLp.ext fun j => ?_)⟩
    refine (linearHom_apply _ j).trans ?_
    have := sum_smul_sum_smul (A j) B y.1
    simp only [smul_eq_mul, h₁] at this
    simpa [mul_comm] using this
  · rintro V _ rfl
    refine ⟨isPoisson_linearHom h₁ hA hB _, isPoisson_linearHom h₂ hA' hB' _, fun a b => ?_,
      fun T f g hf => ?_⟩
    · exact bracket_linearPullback h₃ h₄ (Set.image_subset_iff.2 fun _ h => h.1)
        (Set.image_subset_iff.2 fun _ h => h.2) a b
    · obtain ⟨k, ⟨rfl, rfl⟩, hu⟩ := existsUnique_linearHom_comp h₁ h₂ h₃ h₄ h₅ T f g
      have hk : ((superDomain m m ⊤).incl (V.comap (linearHom A B).toContinuousMap)).comp
          (k.lift hf) = k := incl_comp_lift k hf
      exact ⟨k.lift hf, ⟨congrArg (linearHom A B).comp hk, congrArg (linearHom A' B').comp hk⟩,
        fun h hh => incl_comp_injective
          ((hu (((superDomain m m ⊤).incl _).comp h) hh).trans hk.symm)⟩
  · rintro V _ rfl V' _ rfl y hy
    exact ⟨V ⊓ V', inf_le_left, inf_le_right, .id _, hy, isIsotopicToId_id, rfl⟩

/-- A linear hedgehog fibration preserves the brackets of the coordinates. -/
theorem IsHedgehogFibration.sum_mul (h : IsHedgehogFibration (Y := darboux d hd)
    (Y' := darboux d' hd') (linearHom A B)) (j k : Fin m') :
    ∑ i, A j i * B k i = if j = k then 1 else 0 := by
  obtain ⟨hs, F, 𝒜, hc, ht, -⟩ := h
  obtain ⟨V, hV, ψ, hψ⟩ := hc ⟨0, trivial⟩
  obtain ⟨y, hy⟩ := hs ⟨0, trivial⟩
  exact sum_mul_of_isPoisson (y := y) (hy.symm ▸ hV : (linearHom A B).toContinuousMap y ∈ V)
    (ht V ψ hψ).isPoisson_left j k

end OddSymplecticManifold

end Supermanifold
