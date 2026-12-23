/-
Orthogonality of normalised loops and the double centralizer theorem without a twist.
-/
import Canon.Lemmas.Pivotal.DoubleCentralizer
import Canon.Lemmas.Pivotal.NormalizedLoop

/-!
# Orthogonality of normalised loops, without a pivotal structure

Let `X : I → C` be a finite family of simple objects with two-sided duals, containing the unit
object, such that every object is a finite direct sum of members.  Write `N i = dL i * dR i` for
the product of the two dimensions of `X i` and `M v i = m v i / dR i` for the normalised loop
coloured `X i` around `X v`.  If the unit is the only member that centralizes all members, then

* `Pivotal.sum_normalized_mul_dual`: `∑ i, N i * M y i * M z i` is `D / N y` for `z = dual y` and
  `0` otherwise, where `D = ∑ i, N i`;
* `Pivotal.sum_normalized_mul_dual_column`: the relations between the columns that follow when
  `D ≠ 0`;
* `Pivotal.mem_of_forall_monodromy_eq_id`: the double centralizer theorem, when in addition the
  sums of the `N i` over non-empty sets of indices are not zero.

No trace, twist or pivotal structure is assumed.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

section unit

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y]

omit [ExactPairing Y' Y] in
/-- A morphism from the unit object to `Y ⊗ Y'` is a multiple of the coevaluation, when the
endomorphisms of `Y'` are scalars. -/
theorem exists_eq_smul_coevaluation (hY' : ∀ f : Y' ⟶ Y', ∃ c : k, f = c • 𝟙 Y')
    (f : 𝟙_ C ⟶ Y ⊗ Y') : ∃ a : k, f = a • η_ Y Y' := by
  let e := tensorLeftHomEquiv (𝟙_ C) Y Y' Y'
  obtain ⟨a, ha⟩ := hY' ((ρ_ Y').inv ≫ e.symm f)
  refine ⟨a, ?_⟩
  have h : e.symm f = a • (ρ_ Y').hom := by
    rw [← (ρ_ Y').hom_inv_id_assoc (e.symm f), ha, Linear.comp_smul, Category.comp_id]
  rw [← e.apply_symm_apply f, h]
  simp only [e, tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]
  congr 1
  monoidal

omit [ExactPairing Y Y'] in
/-- A morphism from `Y ⊗ Y'` to the unit object is a multiple of the evaluation, when the
endomorphisms of `Y'` are scalars. -/
theorem exists_eq_smul_evaluation (hY' : ∀ f : Y' ⟶ Y', ∃ c : k, f = c • 𝟙 Y')
    (f : Y ⊗ Y' ⟶ 𝟙_ C) : ∃ a : k, f = a • ε_ Y' Y := by
  let e := tensorLeftHomEquiv Y' Y' Y (𝟙_ C)
  obtain ⟨a, ha⟩ := hY' (e f ≫ (ρ_ Y').hom)
  refine ⟨a, ?_⟩
  have h : e f = a • (ρ_ Y').inv := by
    rw [← Category.comp_id (e f), ← (ρ_ Y').hom_inv_id, ← Category.assoc, ha, Linear.smul_comp,
      Category.id_comp]
  rw [← e.symm_apply_apply f, h]
  simp only [e, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp]
  congr 1
  monoidal

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Closing the left factor of the evaluation followed by the coevaluation gives the identity. -/
theorem leftPartialTrace_evaluation_comp_coevaluation :
    leftPartialTrace Y Y' (ε_ Y' Y ≫ η_ Y Y' : Y ⊗ Y' ⟶ Y ⊗ Y') = 𝟙 Y' := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y' Y ▷ Y' ⊗≫ Y' ◁ ε_ Y' Y) ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

end unit

section orthogonality

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {I : Type*} [Fintype I] [DecidableEq I] (X X' : I → C)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]
  (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
  (hX : ∀ i, 𝟙 (X i) ≠ 0) (hdec : ∀ Z : C, Nonempty (Decomposition X Z))
  (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
  (m : I → I → k) (hm : ∀ v i, encircle (X i) (X' i) (X v) = m v i • 𝟙 (X v))
  (dL dR : I → k) (hdL : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = dL i • 𝟙 (𝟙_ C))
  (hdR : ∀ i, rightTrace (X i) (X' i) (𝟙 (X i)) = dR i • 𝟙 (𝟙_ C))
  (hcen : ∀ w, (∀ u, monodromy (X w) (X u) = 𝟙 (X w ⊗ X u)) → w = one)

include o hX hdual in
omit [Fintype I] [DecidableEq I] [Linear k C] [MonoidalLinear k C] [BraidedCategory C]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The duality of indices is injective. -/
theorem dualIndex_injective : Function.Injective dual := by
  intro a b h
  by_contra hab
  obtain ⟨ea⟩ := hdual a
  obtain ⟨eb⟩ := hdual b
  have hz : (ea ≪≫ eqToIso (congrArg X h) ≪≫ eb.symm).hom = 0 :=
    (homOrthogonal_dual o).eq_zero hab _
  apply id_ne_zero_dual (X a) (X' a) (hX a)
  rw [← (ea ≪≫ eqToIso (congrArg X h) ≪≫ eb.symm).hom_inv_id, hz, Limits.zero_comp]

include hX hm hdR in
omit [Fintype I] [DecidableEq I] in
/-- A loop around a strand that centralizes its colour is the right dimension of the colour. -/
theorem loop_eq_rightDim_of_monodromy_eq_id (v i : I)
    (h : monodromy (X v) (X i) = 𝟙 (X v ⊗ X i)) : m v i = dR i := by
  have h2 := hm v i
  rw [encircle, h, rightPartialTrace_id, hdR i] at h2
  have h3 : (dR i - m v i) • 𝟙 (X v) = 0 := by
    rw [sub_smul, ← h2]
    simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact (sub_eq_zero.mp h4).symm
  · exact absurd h4 (hX v)

include o hs hX e1 hdual hm hdL in
omit [Fintype I] [DecidableEq I] in
/-- The sum over a closed set of colours of the loops weighted by the left dimensions vanishes
on a member of the family that does not centralize that set. -/
theorem sum_loop_eq_zero (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (w : I) (hw : ¬ ∀ i ∈ K, monodromy (X w) (X i) = 𝟙 (X w ⊗ X i)) :
    ∑ i ∈ K, dL i * m w i = 0 := by
  obtain ⟨u, hu⟩ := not_forall.mp hw
  obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
  have hkill := sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X X' dL hdL o hs hX
    one e1 dual hdual K hone hKdual hKdec (X w) u huK
  have hsum : ∑ i ∈ K, dL i • encircle (X i) (X' i) (X w) =
      (∑ i ∈ K, dL i * m w i) • 𝟙 (X w) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hm, smul_smul]
  rw [hsum] at hkill
  by_contra hne
  apply hu
  have h2 : (∑ i ∈ K, dL i * m w i) • monodromy (X w) (X u) =
      (∑ i ∈ K, dL i * m w i) • 𝟙 (X w ⊗ X u) := by
    simpa using hkill
  exact smul_right_injective _ hne h2

include o hs hX hdec e1 hdR in
omit [BraidedCategory C] [Fintype I] [DecidableEq I] in
/-- The right dimensions of the members are not zero. -/
theorem rightDim_ne_zero (i : I) : dR i ≠ 0 := fun hi =>
  rightTrace_id_ne_zero o hs hX e1 (X i) (X' i) (hs i) (hX i) (hdec _).some
    (by rw [hdR i, hi, zero_smul])

include o hs hX hdec e1 hdL in
omit [BraidedCategory C] [Fintype I] [DecidableEq I] in
/-- The left dimensions of the members are not zero. -/
theorem leftDim_ne_zero (i : I) : dL i ≠ 0 :=
  dim_ne_zero_of_decomposition X X' dL hdL o hs hX ⟨one, ⟨e1⟩⟩ i (hdec _)

include o hs hX hdec e1 hdual hm hdL hdR hcen in
/-- **Orthogonality of the rows of the matrix of normalised loops**: `∑ i, N i * M y i * M z i`
is `D / N y` if `z` is the dual of `y`, and `0` otherwise. -/
theorem sum_normalized_mul_dual (y z : I) :
    ∑ i, dL i * dR i * (m y i / dR i) * (m z i / dR i) =
      if z = dual y then (∑ i, dL i * dR i) / (dL y * dR y) else 0 := by
  have hR := rightDim_ne_zero X X' o hs hX hdec one e1 dR hdR
  have hL := leftDim_ne_zero X X' o hs hX hdec one e1 dL hdL
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hX one
    rw [← e1.hom_inv_id, ← Category.comp_id e1.hom, h]
    simp
  have hunit' : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C) := by
    intro g
    obtain ⟨c, hc⟩ := hs one (e1.hom ≫ g ≫ e1.inv)
    refine ⟨c, ?_⟩
    calc g = e1.inv ≫ (e1.hom ≫ g ≫ e1.inv) ≫ e1.hom := by simp
      _ = c • 𝟙 (𝟙_ C) := by rw [hc]; simp
  have hnot : ∀ w, w ≠ one → ∑ i, dL i * m w i = 0 := fun w hw =>
    sum_loop_eq_zero X X' o hs hX one e1 dual hdual m hm dL hdL Finset.univ
      (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
      (fun y _ z _ => ⟨(hdec _).some, fun j => Finset.mem_univ _⟩) w
      fun h => hw (hcen w fun u => h u (Finset.mem_univ _))
  split_ifs with hz
  · subst hz
    obtain ⟨ez⟩ := hdual y
    obtain ⟨D⟩ := hdec (X y ⊗ X' y)
    have hmZ : ∀ i, encircle (X i) (X' i) (X' y) = m (dual y) i • 𝟙 (X' y) := fun i =>
      encircle_eq_smul_of_iso (X i) (X' i) ez.symm (hm (dual y) i)
    have hZ : leftTrace (X' y) (X y) (𝟙 (X' y)) = dR y • 𝟙 (𝟙_ C) := by
      rw [← hdR y]
      simp [leftTrace, rightTrace]
    have hY' : ∀ f : X' y ⟶ X' y, ∃ c : k, f = c • 𝟙 (X' y) :=
      scalarEnd_dual (X y) (X' y) (hs y)
    -- the summand isomorphic to the unit is unique
    have hone : ∀ j, D.idx j = one → ∃ a b : k, a ≠ 0 ∧ a * b * dR y = 1 ∧
        (∀ h : X one = X (D.idx j), e1.inv ≫ eqToHom h ≫ D.ι j = a • η_ (X y) (X' y)) ∧
        D.π j ≫ D.ι j = (a * b) • (ε_ (X' y) (X y) ≫ η_ (X y) (X' y)) := by
      intro j hj
      have hh : X one = X (D.idx j) := by rw [hj]
      let e : X (D.idx j) ≅ 𝟙_ C := eqToIso hh.symm ≪≫ e1
      obtain ⟨a, ha⟩ := exists_eq_smul_coevaluation (X y) (X' y) hY' (e.inv ≫ D.ι j)
      obtain ⟨b, hb⟩ := exists_eq_smul_evaluation (X y) (X' y) hY' (D.π j ≫ e.hom)
      have hη : η_ (X y) (X' y) ≫ ε_ (X' y) (X y) = dR y • 𝟙 (𝟙_ C) := by
        rw [← hdR y]
        simp [rightTrace]
      have hab : a * b * dR y = 1 := by
        have h := congrArg₂ (fun p q => p ≫ q) ha hb
        simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, hη, smul_smul] at h
        rw [← Category.assoc (D.ι j), D.ι_π, Category.id_comp, e.inv_hom_id] at h
        by_contra hne
        apply h1
        have h' : (a * b * dR y - 1) • 𝟙 (𝟙_ C) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero, show a * b * dR y = b * (a * dR y) by ring]
          exact h.symm
        exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)
      refine ⟨a, b, ?_, hab, fun h => by simpa [e] using ha, ?_⟩
      · rintro rfl
        simp at hab
      · calc D.π j ≫ D.ι j = (D.π j ≫ e.hom) ≫ (e.inv ≫ D.ι j) := by simp
          _ = _ := by rw [ha, hb]; simp [smul_smul]
    have huniq : ∀ j j', D.idx j = one → D.idx j' = one → j = j' := by
      intro j j' hj hj'
      by_contra hne
      obtain ⟨a, b, ha, -, hι, -⟩ := hone j hj
      obtain ⟨a', b', ha', -, hι', -⟩ := hone j' hj'
      have hh : X one = X (D.idx j) := by rw [hj]
      have hh' : X one = X (D.idx j') := by rw [hj']
      have hs1 : e1.inv ≫ eqToHom hh ≫ D.ι j =
          (a / a') • (e1.inv ≫ eqToHom hh' ≫ D.ι j') := by
        rw [hι hh, hι' hh', smul_smul, div_mul_cancel₀ _ ha']
      apply hX (D.idx j)
      have := congrArg (fun p => p ≫ D.π j) hs1
      simp only [Category.assoc, D.ι_π, Linear.smul_comp, D.ι_π_ne j' j (Ne.symm hne),
        Limits.comp_zero, smul_zero, Category.comp_id] at this
      rw [← cancel_epi (e1.inv ≫ eqToHom hh), Category.comp_id, this, Limits.comp_zero]
    have hex : ∃ j, D.idx j = one := by
      by_contra hno
      push Not at hno
      have hη0 : η_ (X y) (X' y) = 0 := by
        rw [← D.comp_total (η_ (X y) (X' y))]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [show η_ (X y) (X' y) ≫ D.π j = 0 from ?_, Limits.zero_comp]
        rw [← Category.id_comp (η_ (X y) (X' y) ≫ D.π j), ← e1.inv_hom_id, Category.assoc,
          o.eq_zero (Ne.symm (hno j)) (e1.hom ≫ η_ (X y) (X' y) ≫ D.π j), Limits.comp_zero]
      have h := hdR y
      rw [rightTrace, hη0, Limits.zero_comp] at h
      exact hR y ((smul_eq_zero.mp h.symm).resolve_right h1)
    obtain ⟨j₀, hj₀⟩ := hex
    choose τ hτ using fun j => hunit' (leftTrace (X y ⊗ X' y) (X y ⊗ X' y) (D.π j ≫ D.ι j))
    have hτ0 : τ j₀ = 1 := by
      obtain ⟨a, b, -, hab, -, hp⟩ := hone j₀ hj₀
      have h := hτ j₀
      rw [hp, leftTrace_smul, leftTrace_tensor,
        leftPartialTrace_evaluation_comp_coevaluation, hZ, smul_smul, hab] at h
      have h' : (τ j₀ - 1) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, ← h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right h1)
    have key : ∀ i, dL i * dR i * (m y i / dR i) * (m (dual y) i / dR i) * (dL y * dR y) =
        ∑ j, τ j * (dL i * m (D.idx j) i) := by
      intro i
      have h := encircle_mul_encircle_eq_sum_of_decomposition (X i) (X' i) (X y) (X' y) (X' y)
        (X y) h1 (hs i) (hdR i) (hdL y) hZ (hm y i) (hmZ i) D (fun j => m (D.idx j) i) τ
        (fun j => hm (D.idx j) i) hτ
      calc
        dL i * dR i * (m y i / dR i) * (m (dual y) i / dR i) * (dL y * dR y) =
            dL i / dR i * (m y i * dL y * (m (dual y) i * dR y)) := by
          have := hR i
          field_simp
        _ = dL i * ∑ j, m (D.idx j) i * τ j := by
          rw [h, ← mul_assoc, div_mul_cancel₀ _ (hR i)]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq_div_iff (mul_ne_zero (hL y) (hR y)), Finset.sum_mul]
    simp only [key]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by
      rw [hnot _ fun h => hj (huniq j j₀ h hj₀), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      hτ0, one_mul, hj₀]
    exact Finset.sum_congr rfl fun i _ => by
      rw [loop_eq_rightDim_of_monodromy_eq_id X X' hX m hm dR hdR one i
        (monodromy_one_eq_id X one e1 (X i)).1]
  · obtain ⟨D⟩ := hdec (X y ⊗ X z)
    have hne : ∀ j, D.idx j ≠ one := by
      intro j hj
      have hh : X one = X (D.idx j) := by rw [hj]
      let f : 𝟙_ C ⟶ X y ⊗ X z := e1.inv ≫ eqToHom hh ≫ D.ι j
      obtain ⟨ey⟩ := hdual y
      let e := tensorLeftHomEquiv (𝟙_ C) (X y) (X' y) (X z)
      have h0 : (ρ_ (X' y)).inv ≫ e.symm f = 0 := by
        rw [← Category.id_comp ((ρ_ (X' y)).inv ≫ e.symm f), ← ey.hom_inv_id, Category.assoc,
          o.eq_zero (Ne.symm hz) (ey.inv ≫ (ρ_ (X' y)).inv ≫ e.symm f), Limits.comp_zero]
      have h0' : e.symm f = 0 := by
        rw [← cancel_epi (ρ_ (X' y)).inv, h0, Limits.comp_zero]
      have hf : f = 0 := by
        rw [← e.apply_symm_apply f, h0']
        simp [e, tensorLeftHomEquiv]
      apply hX (D.idx j)
      rw [← cancel_epi (e1.inv ≫ eqToHom hh), Category.comp_id, Limits.comp_zero]
      calc e1.inv ≫ eqToHom hh = f ≫ D.π j := by simp [f, D.ι_π]
        _ = 0 := by rw [hf, Limits.zero_comp]
    have h := sum_normalized_encircle_mul_eq_zero (X y) (X' y) (X z) (X' z) X X' h1 hunit' hs dL
      hdR hR (hdL y) (hL y) (hdL z) (hL z) (fun i => hm y i) (fun i => hm z i) D
      (fun i j => m (D.idx j) i) (fun i j => hm (D.idx j) i) fun j => hnot _ (hne j)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hR i
    field_simp

include o hs hX hdec e1 hdual hm hdL hdR hcen in
/-- **Orthogonality of the columns of the matrix of normalised loops**:
`∑ w, N i * N w * M (dual w) i * M w j` is `D` for `i = j` and `0` otherwise, if `D ≠ 0`. -/
theorem sum_normalized_mul_dual_column (hD : ∑ i, dL i * dR i ≠ 0) (i j : I) :
    ∑ w, dL i * dR i * (dL w * dR w) * (m (dual w) i / dR i) * (m w j / dR j) =
      if i = j then ∑ l, dL l * dR l else 0 := by
  set D := ∑ l, dL l * dR l with hDdef
  let M : Matrix I I k := Matrix.of fun v l => m v l / dR l
  let B : Matrix I I k := Matrix.of fun l w =>
    D⁻¹ * (dL l * dR l * (dL w * dR w) * (m (dual w) l / dR l))
  have hinj := dualIndex_injective X X' o hX dual hdual
  have hMB : M * B = 1 := by
    ext y w
    have h := sum_normalized_mul_dual X X' o hs hX hdec one e1 dual hdual m hm dL dR hdL hdR hcen
      y (dual w)
    have hR := rightDim_ne_zero X X' o hs hX hdec one e1 dR hdR
    have hL := leftDim_ne_zero X X' o hs hX hdec one e1 dL hdL
    calc (M * B) y w = D⁻¹ * (dL w * dR w) *
          ∑ l, dL l * dR l * (m y l / dR l) * (m (dual w) l / dR l) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by simp only [M, B, Matrix.of_apply]; ring
      _ = _ := by
          rw [h, Matrix.one_apply]
          by_cases hyw : y = w
          · subst hyw
            rw [if_pos rfl, if_pos rfl]
            have := hL y
            have := hR y
            field_simp
            exact hDdef.symm
          · rw [if_neg fun e => hyw (hinj e).symm, if_neg hyw, mul_zero]
  have hBM' : B * M = 1 := mul_eq_one_comm.mp hMB
  have hBM := congrFun (congrFun hBM' i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hBM
  have : D * ∑ w, B i w * M w j = D * if i = j then 1 else 0 := by rw [hBM]
  rw [Finset.mul_sum] at this
  rw [mul_ite, mul_one, mul_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun w _ => by
    simp only [M, B, Matrix.of_apply]
    field_simp

include o hs hX hdec e1 hdual hm hdL hdR hcen in
/-- **The double centralizer theorem for a family without trace.**  Let the unit be the only
member that centralizes all members and let the sums of the `dL i * dR i` over non-empty sets
of indices be non-zero.  For a set `K` of indices closed under duals and tensor products, a
member centralized by all members that centralize `K` has its index in `K`. -/
theorem mem_of_forall_monodromy_eq_id
    (hpos : ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, dL i * dR i ≠ 0)
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) (z : I)
    (hz : ∀ v, (∀ i ∈ K, monodromy (X v) (X i) = 𝟙 (X v ⊗ X i)) →
      monodromy (X v) (X z) = 𝟙 (X v ⊗ X z)) : z ∈ K := by
  classical
  by_contra hzK
  let K' : Finset I :=
    Finset.univ.filter fun v => ∀ i ∈ K, monodromy (X v) (X i) = 𝟙 (X v ⊗ X i)
  have hmem : ∀ v, v ∈ K' ↔ ∀ i ∈ K, monodromy (X v) (X i) = 𝟙 (X v ⊗ X i) := fun v => by
    simp [K']
  have hR := rightDim_ne_zero X X' o hs hX hdec one e1 dR hdR
  have hL := leftDim_ne_zero X X' o hs hX hdec one e1 dL hdL
  have hone' : one ∈ K' := (hmem _).mpr fun i _ => (monodromy_one_eq_id X one e1 (X i)).1
  have hloop := loop_eq_rightDim_of_monodromy_eq_id X X' hX m hm dR hdR
  -- the weighted sum of the columns of `K` is the indicator of the centralizer
  have hind : ∀ w, ∑ j ∈ K, dL j * dR j * (m w j / dR j) =
      if w ∈ K' then ∑ j ∈ K, dL j * dR j else 0 := by
    intro w
    split_ifs with hw
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hloop w j ((hmem w).mp hw j hj), div_self (hR j), mul_one]
    · rw [← sum_loop_eq_zero X X' o hs hX one e1 dual hdual m hm dL hdL K hone hKdual hKdec w
        (fun h => hw ((hmem w).mpr h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hR j
      field_simp
  have hD := hpos Finset.univ ⟨one, Finset.mem_univ _⟩
  -- the orthogonality of the column `z` with that indicator
  have h : ∑ w, dL z * dR z * (dL w * dR w) * (m (dual w) z / dR z) *
      (∑ j ∈ K, dL j * dR j * (m w j / dR j)) = 0 := by
    calc _ = ∑ j ∈ K, dL j * dR j *
          ∑ w, dL z * dR z * (dL w * dR w) * (m (dual w) z / dR z) * (m w j / dR j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := Finset.sum_eq_zero fun j hj => by
          rw [sum_normalized_mul_dual_column X X' o hs hX hdec one e1 dual hdual m hm dL dR hdL
            hdR hcen hD z j, if_neg (fun e : z = j => hzK (e ▸ hj)), mul_zero]
  simp only [hind, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at h
  have h' : ∑ w ∈ K', dL z * dR z * (dL w * dR w) * (m (dual w) z / dR z) *
      (∑ j ∈ K, dL j * dR j) =
      dL z * dR z * (∑ w ∈ K', dL w * dR w) * ∑ j ∈ K, dL j * dR j := by
    rw [Finset.mul_sum K', Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hloop (dual w) z (hz _ fun i hi =>
      dual_mem_of_forall_monodromy_eq_id X X' dual hdual K w ((hmem w).mp hw) i hi),
      div_self (hR z), mul_one]
  rw [h'] at h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hL z) (hR z)) (hpos K' ⟨one, hone'⟩))
    (hpos K ⟨one, hone⟩) h

end orthogonality

end Pivotal
