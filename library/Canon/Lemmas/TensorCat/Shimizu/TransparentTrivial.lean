/-
An injective pairing map of the coend forces a trivial Müger centre.
-/
import Canon.Lemmas.TensorCat.Shimizu.DeligneCoend
import Canon.Lemmas.TensorCat.Shimizu.Multiplication
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.Lemmas.TensorCat.SimpleDual
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Subobject.ArtinianObject

/-!
# Injectivity of the pairing map forces a trivial Müger centre

Let `C` be a braided finite tensor category over an algebraically closed field with coend `F`
and suppose that `f ↦ ω ∘ (f ⊗ F)` is injective on `Hom (𝟙, F)`.  Writing the coend as the image
of an object of the Deligne square under the exact multiplication functor, the legs of two
non-isomorphic simple objects are independent, so a transparent simple object is the unit.  For
any transparent `X` the difference between the leg of `X` and the leg of the unit after the
evaluation then has no invariants, hence vanishes; on the Deligne square this says that the
identity of the dual of `X` factors through copies of the unit object
(`TensorCat.hasTrivialMugerCenter_of_injective_pairing`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v

namespace TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [LeftRigidCategory C] [Simple (𝟙_ C)]

include k in
/-- If the pairing map `Hom (𝟙, F) → Hom (F, 𝟙)` of the coend is injective, every transparent
object is a finite direct sum of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_injective_pairing {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hinj : Function.Injective fun f : 𝟙_ C ⟶ F => (λ_ F).inv ≫ f ▷ F ≫ ω) :
    HasTrivialMugerCenter C := by
  have hrig : Nonempty (RigidCategory C) :=
    ⟨BraidedCategory.rigidCategoryOfLeftRigidCategory⟩
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hend : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, e = c • 𝟙 _ := fun e =>
    (endomorphism_simple_eq_smul_id k e).imp fun c h => h.symm
  have monoL : ∀ (Y : C) {A B : C} (f : A ⟶ B), Mono f → Mono (Y ◁ f) := fun Y _ _ f _ =>
    have := (tensorLeftAdjunction Y (Yᘁ : C)).isRightAdjoint
    (tensorLeft Y).map_mono f
  have monoR : ∀ (Y : C) {A B : C} (f : A ⟶ B), Mono f → Mono (f ▷ Y) := fun Y _ _ f _ =>
    have := (tensorRightAdjunction (ᘁY : C) Y).isRightAdjoint
    (tensorRight Y).map_mono f
  have epiR : ∀ (Y : C) {A B : C} (f : A ⟶ B), Epi f → Epi (f ▷ Y) := fun Y _ _ f _ =>
    have := (tensorRightAdjunction Y (Yᘁ : C)).isLeftAdjoint
    (tensorRight Y).map_epi f
  have hdual : ∀ S : C, Simple S → Simple (ᘁS : C) := fun S _ =>
    simple_of_simple_rightDual (ᘁS : C) S (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩)
      (fun W => ⟨ᘁW, ⟨inferInstance⟩⟩)
  -- the coend on the Deligne square
  obtain ⟨P, _, _, _, T, _, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, hMlim, hMzero, ⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, hbij, hjev, huniq, hA⟩ := exists_coend_on_deligneSquare hT hM ψ
  obtain ⟨b, hb⟩ := hT.abelian
  subst hb
  obtain ⟨hMadd, -, hMcol⟩ := hM
  obtain ⟨θ, hθ, -⟩ := hF.2 (fun X => (ψ.inv.app X).app (ᘁX : C) ≫ M.map (j X)) hA.1
  obtain ⟨θ', hθ', -⟩ := hA.2 i hF.1
  have hθθ' : θ ≫ θ' = 𝟙 F := (hF.2 i hF.1).unique
    (fun X => by rw [← Category.assoc, hθ, hθ']) (fun X => Category.comp_id _)
  -- a unit object and an element of its leg with evaluation `1`
  obtain ⟨O, ⟨eO⟩⟩ : ∃ O : C, Nonempty (O ≅ 𝟙_ C) := ⟨_, ⟨Iso.refl _⟩⟩
  have hO : mugerCenter C O := fun Z _ => (centralize_unit_left Z).of_iso_left eO.symm
  have : Simple O := Simple.of_iso eO
  obtain ⟨g, hg, -⟩ := existsUnique_whiskerLeft_evaluation
    (X := O) (Y := 𝟙_ C) ((ρ_ O).hom ≫ eO.hom)
  let u : 𝟙_ C ⟶ O ⊗ (ᘁO : C) := eO.inv ≫ (ρ_ O).inv ≫ O ◁ g
  have hu : u ≫ ε_ (ᘁO : C) O = 𝟙 _ := by
    simp only [u, Category.assoc, hg]
    simp
  have : Simple (ᘁO : C) := hdual O inferInstance
  have hPO : Simple ((T.obj O).obj (ᘁO : C)) := hT.simple_obj_obj O (ᘁO : C)
  have hjO : j O ≠ 0 := fun h => by
    have h' := hjev O
    rw [h, M.map_zero, zero_comp, comp_zero] at h'
    exact id_nonzero (𝟙_ C) (by rw [← hu, ← h', comp_zero])
  have : Mono (j O) := mono_of_nonzero_from_simple hjO
  -- a transparent simple object is isomorphic to the unit object
  have hsimple : ∀ S : C, Simple S → mugerCenter C S → Nonempty (S ≅ 𝟙_ C) := by
    intro S hS hSt
    by_contra hne
    have : Simple (ᘁS : C) := hdual S hS
    have hPS : Simple ((T.obj S).obj (ᘁS : C)) := hT.simple_obj_obj S (ᘁS : C)
    have hhom : ∀ f : S ⟶ O, f = 0 := fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hne ⟨asIso f ≪≫ eO⟩
    have hzero : ∀ f : (T.obj S).obj (ᘁS : C) ⟶ (T.obj O).obj (ᘁO : C), f = 0 := fun f => by
      induction f using hT.hom_induction with
      | zero => rfl
      | pure a b =>
        obtain rfl := hhom a
        have : (T.flip.obj (ᘁS : C)).Additive := (hT.isRightExactBilinear.2 _).1
        have h0 : (T.map (0 : S ⟶ O)).app (ᘁS : C) = 0 := (T.flip.obj (ᘁS : C)).map_zero S O
        rw [h0, zero_comp]
      | add a b ha hb => rw [ha, hb, add_zero]
    let π := cokernel.π (j O)
    have hjS : j S ≫ π ≠ 0 := fun h => by
      have h0 : j S = 0 := by
        rw [← Abelian.monoLift_comp (j O) (j S) h, hzero (Abelian.monoLift (j O) (j S) h), zero_comp]
      have h' := hjev S
      rw [h0, M.map_zero, zero_comp, comp_zero] at h'
      have hcz := ExactPairing.coevaluation_evaluation (ᘁS : C) S
      rw [← h', MonoidalPreadditive.zero_whiskerRight, comp_zero] at hcz
      refine id_nonzero S ?_
      have := congrArg (fun t => (ρ_ S).inv ≫ t ≫ (λ_ S).hom) hcz
      simpa using this.symm
    have : Mono (j S ≫ π) := mono_of_nonzero_from_simple hjS
    have : Mono (M.map (j S ≫ π)) := M.map_mono _
    have hmono : Mono (i S ≫ θ ≫ M.map π) := by
      rw [← Category.assoc, hθ]
      change Mono (((ψ.inv.app S).app (ᘁS : C) ≫ M.map (j S)) ≫ M.map π)
      rw [Category.assoc, ← M.map_comp]
      infer_instance
    have hiO : i O ≫ θ ≫ M.map π = 0 := by
      rw [← Category.assoc, hθ]
      change ((ψ.inv.app O).app (ᘁO : C) ≫ M.map (j O)) ≫ M.map π = 0
      rw [Category.assoc, ← M.map_comp, cokernel.condition, M.map_zero, comp_zero]
    let x : 𝟙_ C ⟶ S ⊗ (ᘁS : C) := η_ (ᘁS : C) S ≫ (β_ (ᘁS : C) S).hom
    obtain ⟨c, hc⟩ := hend (x ≫ ε_ (ᘁS : C) S)
    have heq : x ≫ i S = (c • u) ≫ i O := hinj <| (hF.2 (fun Y => i Y ≫ (λ_ F).inv ≫
        (x ≫ i S) ▷ F ≫ ω) (fun _ _ f => by
          simp only [Functor.id_map]
          rw [reassoc_of% (hF.1 f)])).unique (fun _ => rfl) (fun Y => by
      rw [evaluation_pairing_of_mugerCenter hω hSt, evaluation_pairing_of_mugerCenter hω hO,
        hc, Linear.smul_comp, hu])
    have hx : x = 0 := by
      rw [← cancel_mono (i S ≫ θ ≫ M.map π), ← Category.assoc, heq, Category.assoc, hiO,
        comp_zero, zero_comp]
    have hη : η_ (ᘁS : C) S = 0 := by
      have := congrArg (fun t => t ≫ (β_ (ᘁS : C) S).inv) hx
      simpa [x] using this
    refine id_nonzero S ?_
    have h1 := ExactPairing.coevaluation_evaluation (ᘁS : C) S
    rw [hη, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h1
    have := congrArg (fun t => (ρ_ S).inv ≫ t ≫ (λ_ S).hom) h1
    simpa using this.symm
  -- the leg of a transparent object factors through that of the unit object
  have hleg : ∀ X : C, mugerCenter C X → i X = ε_ (ᘁX : C) X ≫ u ≫ i O := by
    intro X hX
    rw [← sub_eq_zero]
    set d := i X - ε_ (ᘁX : C) X ≫ u ≫ i O with hd
    let p := Abelian.factorThruImage d
    have hp : p ≫ Abelian.image.ι d = d := Abelian.image.fac d
    have hKt : mugerCenter C (Abelian.image d) :=
      mugerCenter_of_epi (fun Y hY => (hX Y hY).tensor_left (mugerCenter_leftDual hX Y hY)) p
        fun Y => epiR Y p inferInstance
    have hkill : ∀ Y, (Abelian.image.ι d ⊗ₘ i Y) ≫ ω = 0 := fun Y => by
      have := epiR (Y ⊗ (ᘁY : C)) p inferInstance
      rw [← cancel_epi (p ▷ (Y ⊗ (ᘁY : C))), comp_zero, ← tensorHom_id, ← Category.assoc,
        tensorHom_comp_tensorHom, hp, Category.id_comp, hd,
        tensorHom_pairing_eq_zero hω hX hO hu]
    have hinv : ∀ z : 𝟙_ C ⟶ Abelian.image d, z = 0 := by
      intro z
      have h0 : z ≫ Abelian.image.ι d = 0 := hinj <| (hF.2 (fun Y => i Y ≫ (λ_ F).inv ≫
        (z ≫ Abelian.image.ι d) ▷ F ≫ ω) (fun _ _ f => by
          simp only [Functor.id_map]
          rw [reassoc_of% (hF.1 f)])).unique (fun _ => rfl) (fun Y => by
        simp only [MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
        rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight, Category.assoc,
          whisker_exchange_assoc, whisker_exchange_assoc, ← tensorHom_def_assoc, hkill,
          comp_zero, comp_zero])
      exact zero_of_comp_mono (Abelian.image.ι d) h0
    have hK : IsZero (Abelian.image d) := by
      by_contra hK
      have := ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (Abelian.image d)).1
        (IsLocallyFinite.hasFiniteLength (k := k) _)).1
      obtain ⟨S, hS⟩ := exists_simple_subobject hK
      obtain ⟨e⟩ := hsimple _ hS (mugerCenter_of_mono hKt S.arrow
        fun Y => ⟨monoL Y _ inferInstance, monoR Y _ inferInstance⟩)
      have h0 := hinv (e.inv ≫ S.arrow)
      exact id_nonzero (𝟙_ C) (by
        rw [← e.inv_hom_id, zero_of_comp_mono _ h0, zero_comp])
    rw [← hp, hK.eq_of_tgt p 0, zero_comp]
  intro X hX
  -- apply the previous step to the right dual of `X`
  obtain ⟨X', ⟨pX⟩⟩ : ∃ X' : C, Nonempty (ExactPairing X X') := ⟨(Xᘁ : C), ⟨inferInstance⟩⟩
  have hX' : mugerCenter C X' := fun Y hY =>
    (hX Y hY).of_exactPairing (X' := X')
  let W : C := (ᘁX' : C)
  let eW : W ≅ X := leftDualIso (Y := X') HasLeftDual.exact pX
  have hzero : j X' ≫ cokernel.π (j O) = 0 := by
    set q := j X' ≫ cokernel.π (j O) with hq
    have hMq : M.map q = 0 := by
      have h1 : ((ψ.inv.app X').app (ᘁX' : C) ≫ M.map (j X')) ≫
          M.map (cokernel.π (j O)) = 0 := by
        rw [← hθ X', hleg _ hX', Category.assoc, Category.assoc, Category.assoc,
          ← Category.assoc (i O) θ, hθ O]
        have h2 : ((ψ.inv.app O).app (ᘁO : C) ≫ M.map (j O)) ≫ M.map (cokernel.π (j O)) = 0 := by
          rw [Category.assoc, ← M.map_comp, cokernel.condition, M.map_zero, comp_zero]
        rw [h2]
        simp
      rw [Category.assoc, ← M.map_comp, ← hq] at h1
      exact (cancel_epi ((ψ.inv.app X').app (ᘁX' : C))).1 (h1.trans comp_zero.symm)
    have hMimg : IsZero (M.obj (Abelian.image q)) := by
      have : Epi (M.map (Abelian.factorThruImage q)) := M.map_epi _
      have : Mono (M.map (Abelian.image.ι q)) := M.map_mono _
      refine (IsZero.iff_id_eq_zero _).2 ?_
      rw [← cancel_epi (M.map (Abelian.factorThruImage q)), ← cancel_mono
        (M.map (Abelian.image.ι q)), Category.comp_id, comp_zero, zero_comp, ← M.map_comp,
        Abelian.image.fac, hMq]
    rw [← Abelian.image.fac q, (hMzero _ hMimg).eq_of_src (Abelian.image.ι q) 0, comp_zero]
  let f := Abelian.monoLift (j O) (j X') hzero
  have hf : f ≫ j O = j X' := Abelian.monoLift_comp _ _ _
  have hdin : ∀ {X Y : C} (f : X ⟶ Y),
      (T.map f).app (ᘁY : C) ≫ j Y = (T.obj X).map (ᘁf) ≫ j X := fun {X Y} f => by
    apply (hbij _).1
    show M.map _ ≫ ev = M.map _ ≫ ev
    rw [← cancel_epi ((ψ.inv.app X).app (ᘁY : C))]
    have h1 := congrArg (fun t => t ≫ ev) (hA.1 f)
    simp only [Functor.id_map, Category.assoc] at h1
    have hn₁ : f ▷ (ᘁY : C) ≫ (ψ.inv.app Y).app (ᘁY : C) =
        (ψ.inv.app X).app (ᘁY : C) ≫ M.map ((T.map f).app (ᘁY : C)) :=
      congrArg (fun t => t.app (ᘁY : C)) (ψ.inv.naturality f)
    have hn₂ : X ◁ (ᘁf) ≫ (ψ.inv.app X).app (ᘁX : C) =
        (ψ.inv.app X).app (ᘁY : C) ≫ M.map ((T.obj X).map (ᘁf)) := (ψ.inv.app X).naturality (ᘁf)
    rw [M.map_comp, M.map_comp, Category.assoc, Category.assoc, ← reassoc_of% hn₁,
      ← reassoc_of% hn₂]
    exact h1
  have hfac : ∃ (g' : (ᘁX' : C) ⟶ (ᘁX' : C)),
      (T.obj X').map g' ≫ j X' = f ≫ j O ∧
      ∃ (r : ℕ) (b : Fin r → (W ⟶ (ᘁO : C))) (a : Fin r → ((ᘁO : C) ⟶ W)),
        g' = ∑ t, b t ≫ a t := by
    clear hf
    have : (T.obj X').Additive := (hT.isRightExactBilinear.1 _).1
    induction f using hT.hom_induction with
    | zero => exact ⟨0, by rw [Functor.map_zero, zero_comp, zero_comp], 0, Fin.elim0, Fin.elim0,
        by simp⟩
    | pure a b =>
      refine ⟨b ≫ ᘁa, ?_, 1, fun _ => b, fun _ => ᘁa, by simp⟩
      rw [Functor.map_comp, Category.assoc, ← hdin a, NatTrans.naturality_assoc, Category.assoc]
    | add p q hp hq =>
      obtain ⟨g₁, h₁, r₁, b₁, a₁, e₁⟩ := hp
      obtain ⟨g₂, h₂, r₂, b₂, a₂, e₂⟩ := hq
      exact ⟨g₁ + g₂, by rw [Functor.map_add, Preadditive.add_comp, h₁, h₂, Preadditive.add_comp],
        r₁ + r₂, Fin.append b₁ b₂, Fin.append a₁ a₂, by simp [Fin.sum_univ_add, e₁, e₂]⟩
  obtain ⟨g', hg', r, b, a, hsum⟩ := hfac
  have hg'1 : g' = 𝟙 W := (huniq (j X')).unique (hg'.trans hf)
    (by rw [(T.obj X').map_id]; exact Category.id_comp _)
  have hgne : g ≠ 0 := fun h => id_nonzero (𝟙_ C) (by
    rw [← hu]
    simp [u, h])
  have : IsIso g := isIso_of_hom_simple hgne
  refine exists_bicone_unit_of_sum_comp_eq_id k hend (fun t => eW.inv ≫ b t ≫ inv g)
    (fun t => g ≫ a t ≫ eW.hom) ?_
  have h2 : ∑ t, b t ≫ a t = 𝟙 W := by rw [← hsum, hg'1]
  calc ∑ t, (eW.inv ≫ b t ≫ inv g) ≫ g ≫ a t ≫ eW.hom
      = eW.inv ≫ (∑ t, b t ≫ a t) ≫ eW.hom := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [h2, Category.id_comp, Iso.inv_hom_id]

end TensorCat
