import Canon.Lemmas.TensorCat.TubeSemisimple
import Canon.Lemmas.TensorCat.TubeVecG
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.VecG.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The completion of the tube category under finite sums has idempotents that do not split

An idempotent `p` of a `k`-linear category with `p End p = k p` cannot split after adding finite
sums when every non-zero object has two independent endomorphisms, since the image would have a
component with only scalar endomorphisms (`StringNet.not_isIdempotentComplete_mat`). In the tube
category of the vector spaces graded by a group with two elements the loop `t` coloured by the
non-trivial line is an involution of the empty family of points, so `(1 + t) / 2` is such an
idempotent, and a strand of either degree may cross any family of points. Hence the completion
under finite sums alone is not idempotent complete
(`StringNet.not_isIdempotentComplete_mat_tubeCat`).
-/

universe w v u

noncomputable section

namespace StringNet

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Autonomous DirectSum

/-- An idempotent with only scalar endomorphisms of its image does not split after adding finite
sums when every non-zero object has two independent endomorphisms. -/
theorem not_isIdempotentComplete_mat {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] {o : A} {p : o ⟶ o} (hpp : p ≫ p = p) (hp0 : p ≠ 0)
    (hpfp : ∀ f : o ⟶ o, ∃ c : k, p ≫ f ≫ p = c • p)
    (h2 : ∀ L : A, 𝟙 L ≠ 0 → ∃ f : Fin 2 → (L ⟶ L), LinearIndependent k f) :
    ¬ IsIdempotentComplete (Mat_ A) := by
  intro hM
  let E := Mat_.embedding A
  obtain ⟨Y, i, r, hir, hri⟩ := hM.idempotents_split (E.obj o) (E.map p)
    (by rw [← E.map_comp, hpp])
  have hY : ∃ l, 𝟙 (Y.X l) ≠ 0 := by
    by_contra! h
    refine hp0 (E.map_injective ?_)
    have hz : 𝟙 Y = 0 := by
      ext a b
      rw [Mat_.id_apply]
      split_ifs with hab
      · subst hab
        exact h a
      · rfl
    rw [E.map_zero, ← hri, ← Category.comp_id r, hz, comp_zero, zero_comp]
  obtain ⟨l, hl⟩ := hY
  let a : Y.X l ⟶ o := i l PUnit.unit
  let b : o ⟶ Y.X l := r PUnit.unit l
  have hab : a ≫ b = 𝟙 (Y.X l) := by
    have h := congrFun (congrFun hir l) l
    rw [Mat_.comp_apply, Mat_.id_apply_self] at h
    exact (Fintype.sum_unique (fun j : PUnit.{1} => i l j ≫ r j l)).symm.trans h
  have hbp : p ≫ b = b := by
    have h : E.map p ≫ r = r := by rw [← hri, Category.assoc, hir, Category.comp_id]
    exact (Fintype.sum_unique (fun _ : PUnit.{1} => p ≫ r PUnit.unit l)).symm.trans
      (congrFun (congrFun h PUnit.unit) l)
  have hap : a ≫ p = a := by
    have h : i ≫ E.map p = i := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
    exact (Fintype.sum_unique (fun j : PUnit.{1} => i l j ≫ p)).symm.trans
      (congrFun (congrFun h l) PUnit.unit)
  have hscal : ∀ f : Y.X l ⟶ Y.X l, ∃ c : k, f = c • 𝟙 (Y.X l) := fun f => by
    obtain ⟨c, hc⟩ := hpfp (b ≫ f ≫ a)
    refine ⟨c, ?_⟩
    calc f = (a ≫ b) ≫ f ≫ (a ≫ b) := by rw [hab, Category.id_comp, Category.comp_id]
      _ = a ≫ (p ≫ (b ≫ f ≫ a) ≫ p) ≫ b := by
        simp only [Category.assoc, hbp]
        rw [reassoc_of% hap]
      _ = c • 𝟙 (Y.X l) := by rw [hc, Linear.smul_comp, Linear.comp_smul, hbp, hab]
  obtain ⟨f, hf⟩ := h2 (Y.X l) hl
  obtain ⟨c₀, hc₀⟩ := hscal (f 0)
  obtain ⟨c₁, hc₁⟩ := hscal (f 1)
  have h := Fintype.linearIndependent_iff.mp hf ![c₁, -c₀]
    (by rw [Fin.sum_univ_two, hc₀, hc₁]; simp [smul_smul, mul_comm])
  have hz : c₀ = 0 := by simpa using h 1
  exact hf.ne_zero 0 (by rw [hc₀, hz, zero_smul])

/-- An involution `t` that is not a scalar, in a space of endomorphisms of dimension two, gives
the idempotent `(1 + t) / 2`, compressed by which every endomorphism is a scalar. -/
theorem exists_idempotent_of_involution {k : Type w} [Field k] [NeZero (2 : k)] {A : Type u}
    [Category.{v} A] [Preadditive A] [Linear k A] {o : A} {t : o ⟶ o} (h1 : 𝟙 o ≠ 0)
    (ht : t ≫ t = 𝟙 o) (hneg : ∀ a : k, a • 𝟙 o ≠ t) (hdim : Module.finrank k (o ⟶ o) = 2) :
    ∃ p : o ⟶ o, p ≫ p = p ∧ p ≠ 0 ∧ ∀ f : o ⟶ o, ∃ c : k, p ≫ f ≫ p = c • p := by
  have hind : LinearIndependent k ![𝟙 o, t] := (LinearIndependent.pair_iff' h1).2 hneg
  have hspan : ∀ f : o ⟶ o, ∃ a b : k, f = a • 𝟙 o + b • t := fun f => by
    let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp [hdim])
    refine ⟨B.repr f 0, B.repr f 1, ?_⟩
    have h := (B.sum_repr f).symm
    simpa [B, Fin.sum_univ_two] using h
  obtain ⟨p, rfl⟩ : ∃ p, p = (2⁻¹ : k) • (𝟙 o + t) := ⟨_, rfl⟩
  have hpt : ((2⁻¹ : k) • (𝟙 o + t)) ≫ t = (2⁻¹ : k) • (𝟙 o + t) := by
    rw [Linear.smul_comp, Preadditive.add_comp, Category.id_comp, ht, add_comm]
  have hpp : ((2⁻¹ : k) • (𝟙 o + t)) ≫ ((2⁻¹ : k) • (𝟙 o + t)) = (2⁻¹ : k) • (𝟙 o + t) := by
    rw [Linear.comp_smul, Preadditive.comp_add, Category.comp_id, hpt, ← two_smul k, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨_, hpp, fun h => ?_, fun f => ?_⟩
  · have h2 : 𝟙 o + t = 0 := (smul_eq_zero.mp h).resolve_left (inv_ne_zero two_ne_zero)
    exact hneg (-1) (by rw [neg_smul, one_smul, eq_neg_of_add_eq_zero_right h2])
  · obtain ⟨a, b, rfl⟩ := hspan f
    refine ⟨a + b, ?_⟩
    generalize (2⁻¹ : k) • (𝟙 o + t) = q at hpp hpt ⊢
    rw [← Category.assoc, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul,
      Category.comp_id, hpt, ← add_smul, Linear.smul_comp, hpp]


/-- The trivial 3-cocycle of a group with two elements. -/
abbrev toricCocycle : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  1

/-- The vector spaces graded by a group with two elements, the input of the toric code. -/
abbrev ToricVec : Type _ :=
  VecG ℂ toricCocycle

private theorem mul_self_eq_one (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  revert x
  decide

/-- A graded vector space that is not zero stays non-zero after tensoring with a line. -/
private theorem not_isZero_tensor (x : Multiplicative (ZMod 2)) {V : ToricVec} (hV : ¬ IsZero V) :
    ¬ IsZero ((VecG.simpleClassEquiv ℂ toricCocycle x).out ⊗ V) := by
  intro h
  obtain ⟨i⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
    toricCocycle x
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := toricCocycle) x x
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := toricCocycle)
  have e : (VecG.simpleClassEquiv ℂ toricCocycle x).out ⊗
      ((VecG.simpleClassEquiv ℂ toricCocycle x).out ⊗ V) ≅ V :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((i ⊗ᵢ i) ≪≫ t ≪≫
      eqToIso (congrArg (VecG.single ℂ 1) (mul_self_eq_one x)) ≪≫ u.symm) V ≪≫ λ_ V
  exact hV (((tensorLeft _).map_isZero h).of_iso e.symm)

/-- A family of points that is not zero in the tube category has at least two independent
endomorphisms: the nets in which a strand of degree zero or one crosses it by the exchange of
the tensor factors. -/
private theorem exists_independent_end (L : TubeCat ℂ ToricVec) (hL : 𝟙 L ≠ 0) :
    ∃ f : Fin 2 → (L ⟶ L), LinearIndependent ℂ f := by
  classical
  let V : ToricVec := listObj (fun X : ToricVec => X) L
  have hV : ¬ IsZero V := by
    intro h
    apply hL
    change Tube.id ℂ V = 0
    rw [Tube.id, ← map_zero (Tube.mk ℂ (V := V) (W := V) (𝟙_ ToricVec))]
    exact congrArg _ (((tensorLeft (𝟙_ ToricVec)).map_isZero h).eq_of_src _ _)
  let cls : Fin 2 → SimpleClass ToricVec := fun j =>
    VecG.simpleClassEquiv ℂ toricCocycle (Multiplicative.ofAdd j)
  have hcls : Function.Injective cls := fun a b h =>
    Multiplicative.ofAdd.injective ((VecG.simpleClassEquiv ℂ _).injective h)
  let β : ∀ a : SimpleClass ToricVec, a.out ⊗ V ≅ V ⊗ a.out := fun a =>
    VecG.braidingIso (fun _ _ => (1 : ℂˣ)) a.out V
  let v : Fin 2 → (⨁ a : SimpleClass ToricVec, (a.out ⊗ V ⟶ V ⊗ a.out)) := fun j =>
    lof ℂ (SimpleClass ToricVec) (fun a => (a.out ⊗ V ⟶ V ⊗ a.out)) (cls j) (β (cls j)).hom
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg
      (component ℂ (SimpleClass ToricVec) (fun a => (a.out ⊗ V ⟶ V ⊗ a.out)) (cls j)) hc
    simp only [map_sum, map_smul, map_zero, v] at h
    rw [Finset.sum_eq_single j (fun l _ hl => by
      rw [component.of, dif_neg (hcls.ne hl), smul_zero]) (by simp), component.lof_self] at h
    refine (smul_eq_zero.mp h).resolve_right fun h0 =>
      not_isZero_tensor (Multiplicative.ofAdd j) hV ?_
    rw [IsZero.iff_id_eq_zero, ← (β (cls j)).hom_inv_id, h0, zero_comp]
  exact ⟨_, hv.map' (Tube.fusionEquiv ℂ V V).toLinearMap (LinearEquiv.ker _)⟩

/-- The loop around the annulus coloured by the non-trivial line is not a multiple of the loop
coloured by the unit object. -/
private theorem smul_loop_ne {X : ToricVec} {g : Multiplicative (ZMod 2)}
    (e : X ≅ VecG.single ℂ 1 g) (hg : g ≠ 1)
    (a : ℂ) :
    a • Tube.mk ℂ (𝟙_ ToricVec) ((ρ_ (𝟙_ ToricVec)).hom ≫ (λ_ (𝟙_ ToricVec)).inv) ≠
      Tube.mk ℂ X ((ρ_ X).hom ≫ (λ_ X).inv) := by
  intro ha
  obtain ⟨i⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
    toricCocycle g
  obtain ⟨j⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
    toricCocycle 1
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := toricCocycle)
  rw [Tube.mk_loop_of_iso ℂ (u ≪≫ j.symm), Tube.mk_loop_of_iso ℂ (e ≪≫ i.symm),
    ← map_smul] at ha
  refine CutNets.mk_out_ne_mk_out ℂ ?_ (fun h0 => ?_) _ ha.symm
  · exact fun h => hg ((VecG.simpleClassEquiv ℂ
      toricCocycle).injective h)
  · have h2 : 𝟙 ((VecG.simpleClassEquiv ℂ toricCocycle g).out ⊗
        𝟙_ ToricVec) = 0 := by
      rw [← (ρ_ _ ≪≫ (λ_ _).symm).hom_inv_id, Iso.trans_hom, Iso.symm_hom, h0, zero_comp]
    exact Simple.not_isZero _ (((IsZero.iff_id_eq_zero _).2 h2).of_iso (ρ_ _).symm)

/-- The completion of the tube category of the vector spaces graded by a group with two elements
under finite sums is not idempotent complete. -/
theorem not_isIdempotentComplete_mat_tubeCat :
    ¬ IsIdempotentComplete (Mat_ (TubeCat ℂ ToricVec)) := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let X : ToricVec := VecG.single ℂ 1 g
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := toricCocycle)
  obtain ⟨m⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := toricCocycle) g g
  have hid : 𝟙 (TubeCat.obj ℂ ([] : List ToricVec)) =
      TubeCat.mk (L := []) (L' := []) (𝟙_ ToricVec)
      ((ρ_ (𝟙_ ToricVec)).hom ≫ (λ_ (𝟙_ ToricVec)).inv) := by
    refine (CutNetCat.id_eq _).trans ?_
    change Tube.mk ℂ _ _ = Tube.mk ℂ _ _
    congr 1
  have hneg : ∀ a : ℂ, a • 𝟙 (TubeCat.obj ℂ ([] : List ToricVec)) ≠
      TubeCat.mk (L := []) (L' := []) X ((ρ_ X).hom ≫ (λ_ X).inv) := fun a => by
    rw [hid]
    exact smul_loop_ne (Iso.refl X) (by decide) a
  have ht : (TubeCat.mk (L := []) (L' := []) X ((ρ_ X).hom ≫ (λ_ X).inv) :
      TubeCat.obj ℂ ([] : List ToricVec) ⟶ TubeCat.obj ℂ []) ≫
        TubeCat.mk (L := []) (L' := []) X ((ρ_ X).hom ≫ (λ_ X).inv) =
      𝟙 (TubeCat.obj ℂ ([] : List ToricVec)) := by
    rw [hid]
    refine ((CutNetCat.mk_comp_mk X X _ _).trans ?_).trans
      (Tube.mk_loop_of_iso ℂ (m ≪≫
        eqToIso (congrArg (VecG.single ℂ 1) (mul_self_eq_one g)) ≪≫ u.symm))
    change Tube.mk ℂ _ _ = Tube.mk ℂ _ _
    congr 1
    monoidal
  have h1 : 𝟙 (TubeCat.obj ℂ ([] : List ToricVec)) ≠ 0 := fun h =>
    hneg 0 (by rw [zero_smul]; exact ((IsZero.iff_id_eq_zero _).2 h).eq_of_src _ _)
  have hdim : Module.finrank ℂ
      (TubeCat.obj ℂ ([] : List ToricVec) ⟶ TubeCat.obj ℂ ([] : List ToricVec)) = 2 :=
    (TubeCat.finrank_hom_vecG (k := ℂ) (G := (Multiplicative (ZMod 2))) [] []).trans (by decide)
  obtain ⟨p, hpp, hp0, hpfp⟩ := exists_idempotent_of_involution h1 ht hneg hdim
  exact not_isIdempotentComplete_mat hpp hp0 hpfp exists_independent_end

end StringNet
