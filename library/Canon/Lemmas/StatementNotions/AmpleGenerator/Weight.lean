import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Mathlib.CategoryTheory.SingleObj

/-!
# Weights of line bundles on a stack with signs

Let the maps of a stack carry signs. A module on it has weight `n` if it has generators on which the
maps act by the `n`-th powers of their signs. Such a module is determined by its weight. The weight
is additive in tensor products.

## Main definitions

* `StatementNotions.HasWeight L ε n`: the module `L` has weight `n` for the signs `ε`.
* `StatementNotions.signTwist L ε`: the twist of `L` by the signs, which raises the weight by one.

## Main results

* `StatementNotions.HasWeight.nonempty_iso`: modules of the same weight are isomorphic.
* `StatementNotions.restrictSection_eq_self_of_iso`: modules that come from a scheme.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

section Scheme

variable {X S Z : Scheme.{u}} (φ : X ⟶ S) {M : S.Modules} {N : X.Modules}

/-- It takes multiples by signs to such multiples. -/
theorem sectionMap_smul (m : (Scheme.Modules.pullback φ).obj M ⟶ N) (s : ℤˣ) (x : Γ(M, ⊤)) :
    sectionMap φ m (s • x) = s • sectionMap φ m x :=
  map_zsmul ((m.app ⊤).hom.comp (pullbackSectionHom φ M (V := ⊤) le_rfl)) (s : ℤ) x

/-- The map of global sections given by the multiple of a map by a sign. -/
theorem smul_sectionMap (m : (Scheme.Modules.pullback φ).obj M ⟶ N) (s : ℤˣ) (x : Γ(M, ⊤)) :
    sectionMap φ (s • m) x = s • sectionMap φ m x := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul]
    rfl

variable {q : S ⟶ Z} {q' : X ⟶ Z} (w : φ ≫ q = q') (M : Z.Modules) (x : Γ(M, ⊤))

/-- The same for the comparison as an isomorphism. -/
theorem sectionMap_compCongrIso :
    sectionMap φ (pullbackCompCongrIso w M).hom (pullbackSectionHom q M (V := ⊤) le_rfl x) =
      pullbackSectionHom q' M (V := ⊤) le_rfl x := by
  subst w
  rw [pullbackCompCongrIso_rfl]
  exact pullbackComp_hom_pullbackSection φ q M (W := ⊤) (U := ⊤) (V := ⊤) le_rfl le_rfl x

/-- The comparison of inverse images along an identity fixes all sections. -/
theorem sectionMap_eq_self {g : X ⟶ X} (hg : g = 𝟙 X) {q : X ⟶ Z} (w : g ≫ q = q)
    (x : Γ((Scheme.Modules.pullback q).obj M, ⊤)) :
    sectionMap g (pullbackCompCongrIso w M).hom x = x := by
  rw [pullbackCompCongrIso_eq_identityMap hg w M]
  subst hg
  exact (pullbackId_hom_pullbackSection _ le_rfl x).trans (res_self x)

end Scheme

section Restriction

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}
  {a b c : Y} (f : a ⟶ b)

variable {X : Over B} {q : ∀ y, π.obj y ⟶ X} {hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a}
  {N : X.left.Modules}

/-- The restriction of a section that comes from a scheme. -/
theorem restrictSection_ofQuasicoherent [N.IsQuasicoherent] (x : Γ(N, ⊤)) :
    restrictSection (ofQuasicoherent q hq N) f (pullbackSectionHom (q b).left N (V := ⊤) le_rfl x) =
      pullbackSectionHom (q a).left N (V := ⊤) le_rfl x := by
  unfold restrictSection
  rw [ofQuasicoherent_map]
  exact sectionMap_compCongrIso _ _ N x

/-- **On a module that comes from a scheme, maps over an identity restrict trivially.** -/
theorem restrictSection_eq_self_of_iso (i : ofScheme q hq N ≅ L) {s : a ⟶ a}
    (hs : (π.map s).left = 𝟙 _) (x : Γ(L.obj a, ⊤)) : restrictSection L s x = x := by
  have key : ∀ z, restrictSection (ofScheme q hq N) s z = z := fun z => by
    unfold restrictSection ofScheme
    rw [ofQuasicoherent_map]
    exact sectionMap_eq_self N.orZero hs _ z
  have hx : (i.hom.app a).app ⊤ ((i.inv.app a).app ⊤ x) = x :=
    congr(($(i.inv_hom_id).app a).app ⊤ x)
  rw [← hx, restrictSection_naturality, key]

end Restriction

section Weight

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}
  (ε : Y ⥤ SingleObj ℤˣ) {m n : ℕ}

/-- The sign of a map. -/
def mapSign {a b : Y} (f : a ⟶ b) : ℤˣ := ε.map f

variable (L n) in
/-- A module has weight `n` if it has generators on which the maps act by the `n`-th powers of their
signs. -/
def HasWeight : Prop :=
  ∃ e : ∀ y, Γ(L.obj y, ⊤), (∀ y, IsGenerator (L.obj y) (e y)) ∧ ∀ (a b) (f : a ⟶ b),
    restrictSection L f (e b) = mapSign ε f ^ n • e a

variable {ε}

/-- **Modules of the same weight are isomorphic.** -/
theorem HasWeight.nonempty_iso (h : HasWeight L ε n) (h' : HasWeight L' ε n) :
    Nonempty (L ≅ L') := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨e', he', hf'⟩ := h'
  have key : ∀ y, ∃ φ : L.obj y ≅ L'.obj y, φ.hom.app ⊤ (e y) = e' y := fun y => by
    obtain ⟨α, hα⟩ := (he y).exists_iso_unit
    obtain ⟨β, hβ⟩ := (he' y).exists_iso_unit
    have h : β.inv.app ⊤ (β.hom.app ⊤ (e' y)) = e' y := congr(($(β.hom_inv_id)).app ⊤ (e' y))
    exact ⟨α ≪≫ β.symm, (congrArg (β.inv.app ⊤) (hα.trans hβ.symm)).trans h⟩
  choose φ hφ using key
  refine ⟨isoMk φ fun {a b} f => ?_⟩
  refine hom_ext_of_generators (ι := Unit) (V := fun _ => ⊤)
    (e := fun _ => pullbackSectionHom (π.map f).left (L.obj b) le_rfl (e b)) iSup_const
    (fun _ => (he b).pullback_top _) fun _ => ?_
  refine (congrArg ((L'.map f).app ⊤) (pullbackSection_naturality (φ b).hom le_rfl (e b))).trans ?_
  rw [hφ]
  refine (hf' a b f).trans (Eq.trans ?_ (congrArg ((φ a).hom.app ⊤) (hf a b f)).symm)
  exact (congrArg (_ • ·) (hφ a).symm).trans (map_zsmul ((φ a).hom.app ⊤).hom (_ : ℤ) (e a)).symm

/-- A module with generators that the maps preserve has weight zero. -/
theorem HasWeight.of_eq (e : ∀ y, Γ(L.obj y, ⊤)) (he : ∀ y, IsGenerator (L.obj y) (e y))
    (hf : ∀ (a b) (f : a ⟶ b), restrictSection L f (e b) = e a) : HasWeight L ε 0 :=
  ⟨e, he, fun a b f => (hf a b f).trans (by rw [pow_zero, one_smul])⟩

/-- The constant structure sheaf has weight zero. -/
theorem hasWeight_const : HasWeight (const π (structureModule B)) ε 0 :=
  .of_eq (fun y => pullbackSectionHom (π.obj y).hom (structureModule B) (V := ⊤) le_rfl
    (1 : Γ(B, ⊤))) (fun _ => (isGenerator_one ⊤).pullback_top _)
    fun _ _ f => restrictSection_const f (structureModule B) (1 : Γ(B, ⊤))

/-- The structure sheaf of a scheme gives a module of weight zero. -/
theorem hasWeight_ofScheme {X : Over B} {q : ∀ y, π.obj y ⟶ X}
    {hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a} :
    HasWeight (ofScheme q hq (structureModule X.left)) ε 0 := by
  rw [ofScheme_eq]
  exact .of_eq (fun y => pullbackSectionHom (q y).left (structureModule X.left) (V := ⊤) le_rfl
    (1 : Γ(X.left, ⊤))) (fun _ => (isGenerator_one ⊤).pullback_top _)
    fun _ _ f => restrictSection_ofQuasicoherent f (N := structureModule X.left) (1 : Γ(X.left, ⊤))

/-- The weight of an inverse image. -/
theorem HasWeight.pullback {Z : Type w'} [Category.{v'} Z] (F : Z ⥤ Y) (h : HasWeight L ε n) :
    HasWeight (L.pullback F) (F ⋙ ε) n :=
  let ⟨e, he, hf⟩ := h
  ⟨fun z => e (F.obj z), fun z => he (F.obj z), fun _ _ f => hf _ _ (F.map f)⟩

/-- The product of multiples by signs. -/
theorem tmul_smul_smul {X : Scheme.{u}} {M N : X.Modules} (s t : ℤˣ) (x : Γ(M, ⊤)) (y : Γ(N, ⊤)) :
    tmul (s • x) (t • y) = (s * t) • tmul x y :=
  (map_zsmul (AddMonoidHom.mk' (tmul · (t • y)) (add_tmul_left · · _)) (s : ℤ) x).trans <|
    (congrArg (s • ·) (map_zsmul (AddMonoidHom.mk' (tmul x) (tmul_add_right x)) (t : ℤ) y)).trans
      (smul_smul _ _ _)

/-- The weight of a tensor product is the sum of the weights. -/
theorem HasWeight.tensor (h : HasWeight L ε m) (h' : HasWeight L' ε n) :
    HasWeight (L.tensor L') ε (m + n) := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨e', he', hf'⟩ := h'
  refine ⟨fun y => tmul (e y) (e' y), fun y => (he y).tmul (he' y), fun a b f => ?_⟩
  refine (restrictSection_tmul f _ _).trans ?_
  rw [hf, hf', pow_add]
  exact tmul_smul_smul _ _ _ _

/-- The weight of a tensor power. -/
theorem HasWeight.tensorPow (h : HasWeight L ε n) : ∀ m, HasWeight (L.tensorPow m) ε (m * n)
  | 0 => (zero_mul n).symm ▸ hasWeight_const
  | m + 1 => (Nat.succ_mul m n).symm ▸ (HasWeight.tensorPow h m).tensor h

/-- A module of weight two has weight zero. -/
theorem HasWeight.zero_of_two (h : HasWeight L ε 2) : HasWeight L ε 0 :=
  let ⟨e, he, hf⟩ := h
  ⟨e, he, fun _ _ _ => (hf _ _ _).trans (by rw [Int.units_sq, pow_zero])⟩

/-- A module of weight zero has a non-zero section. -/
theorem HasWeight.sections_ne_bot (h : HasWeight L ε 0) (y : Y)
    [Nontrivial Γ((π.obj y).left, ⊤)] : L.sections ≠ ⊥ := by
  obtain ⟨e, he, hf⟩ := h
  refine (Submodule.ne_bot_iff _).2 ⟨e, fun a b f => ?_, fun h0 => ?_⟩
  · refine (congrArg ((L.map f).app ⊤) (res_self _).symm).trans ((hf a b f).trans ?_)
    rw [pow_zero, one_smul]
  · refine zero_ne_one (α := Γ((π.obj y).left, ⊤)) ((he y ⊤ le_rfl).1 ?_)
    simp only [res_self]
    rw [congrFun h0 y]
    exact (smul_zero _).trans (smul_zero _).symm

/-- Signs can be taken out of a composite. -/
theorem smul_comp_map_comp {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : D ⥤ C) [F.Additive] {X Y Z : C} {M N : D} (p : X ⟶ Y) (q : Y ⟶ F.obj M) (g : M ⟶ N)
    (f : F.obj N ⟶ Z) (s t : ℤˣ) :
    (s * t) • (p ≫ q ≫ F.map g ≫ f) = p ≫ q ≫ F.map (s • g) ≫ (t • f) := by
  simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul, Units.val_mul, mul_comm]

variable (ε L) in
/-- The twist of a module by the signs. -/
def signTwist : StackModule π where
  obj := L.obj
  map f := mapSign ε f • L.map f
  isIso_map f := by
    obtain h | h := Int.units_eq_one_or (mapSign ε f)
    · rw [h, one_smul]
      infer_instance
    · rw [h, Units.neg_smul, one_smul]
      exact ⟨-inv (L.map f), by simp, by simp⟩
  map_comp f g := by
    have := (pullbackPushforwardAdjunction (π.map f).left).left_adjoint_additive
    have h : mapSign ε (f ≫ g) = mapSign ε g * mapSign ε f := ε.map_comp f g
    refine FurtherNotions.PullbackCoherence.map_comp_of_eq (by simp) ?_
    refine (congrArg₂ (· • ·) h (L.map_comp_eq f g)).trans ?_
    exact smul_comp_map_comp _ _ _ (L.map g) (L.map f) _ _

/-- The weight of a twist. -/
theorem HasWeight.signTwist (h : HasWeight L ε n) : HasWeight (signTwist L ε) ε (n + 1) := by
  obtain ⟨e, he, hf⟩ := h
  refine ⟨e, he, fun a b f => (smul_sectionMap _ (L.map f) _ (e b)).trans ?_⟩
  rw [pow_succ']
  exact (congrArg (mapSign ε f • ·) (hf a b f)).trans (smul_smul _ _ _)

/-- The twist of a line bundle is a line bundle. -/
theorem isLineBundle_signTwist (hL : L.IsLineBundle) : (signTwist L ε).IsLineBundle where
  isLocallyFree := hL.isLocallyFree

end Weight

end StatementNotions

end
