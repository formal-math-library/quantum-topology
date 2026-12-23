import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionAffine
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.FormPairing

/-!
# The pairing with one-forms is perfect on affine opens

Where the one-forms of the base are free on one generator near every point, the sections of the
bundle of `V'` over an affine open are, by a perfect invariant form, the semilinear maps from the
one-forms with values in the bundle of `V` to the one-forms.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.eq_zero_of_formPairing_eq_zero`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_formPairing_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (IsFrame frameMap)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open SatakeTheory.RankOne _root_.AlgebraicGeometry.SchemeTorsor
  _root_.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

variable (X S) in
/-- A generator over `U` of the functions on the neighbourhood that vanish on the diagonal. -/
def IsFormGenerator {U : (X ⊗ S).left.Opens}
    (g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U)) : Prop :=
  ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ U)
    (h₀ : W ≤ (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W),
    Function.Injective (fun a => (firstFst X ▷ S).left.appLE W _ le_rfl a *
      (firstOver X ⊗ S).left.presheaf.map (homOfLE
        (show (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (firstFst X ▷ S).left ⁻¹ᵁ U from
          fun _ hx => hW hx)).op g) ∧
    ∀ x, (firstDiag X ▷ S).left.appLE _ W h₀ x = 0 ↔ ∃ a,
      (firstFst X ▷ S).left.appLE W _ le_rfl a * (firstOver X ⊗ S).left.presheaf.map (homOfLE
        (show (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (firstFst X ▷ S).left ⁻¹ᵁ U from
          fun _ hx => hW hx)).op g = x

/-- Generators restrict to generators. -/
theorem IsFormGenerator.res {U U' : (X ⊗ S).left.Opens}
    {g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U)} (hg : IsFormGenerator X S g)
    (h : U' ≤ U) :
    IsFormGenerator X S ((firstOver X ⊗ S).left.presheaf.map (homOfLE
      (show (firstFst X ▷ S).left ⁻¹ᵁ U' ≤ (firstFst X ▷ S).left ⁻¹ᵁ U from
        fun _ hx => h hx)).op g) := fun W hW h₀ => by
  have e := hg W (hW.trans h) h₀
  simpa only [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using e

/-- The section of the neighbourhood over the preimage lies over the open. -/
theorem le_firstDiag_preimage (W : (X ⊗ S).left.Opens) :
    W ≤ (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, firstDiag_whisker_fst]
  exact le_rfl

section Frame

variable {U : (X ⊗ S).left.Opens} {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)}
  {g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U)}

/-- The frame of the one-forms and its pairings. -/
theorem exists_formFrame (he : P.IsSpanning V e) (hg : IsFormGenerator X S g) :
    ∃ ε : Fin (Module.finrank k V) → Γ(formsModule P V, U), IsFrame (formsModule P V) ε ∧
      ∀ s' i, formPairing B hB U s' (ε i) =
        (firstFst X ▷ S).left.appLE U _ le_rfl (P.bundlePairing B hB U s' (e i)) * g := by
  obtain ⟨ε, hε, hv⟩ := exists_frame_bundleKernel (MapOver.ofPullback P (firstFst X ▷ S))
    (onDiagonal P) firstDiag_whisker_fst (onDiagonal_ofPullback P) g hg he
  refine ⟨ε, hε, fun s' i => ?_⟩
  rw [formPairing_apply, ← bundlePairing_pullSection, mul_comm]
  exact (congrArg _ (hv i)).trans (LinearMap.map_smul _ g _)

include hB in
/-- Over an open with frames a section orthogonal to the forms is zero. -/
theorem eq_zero_of_formPairing_frame (hperf : Function.Bijective B) (he : P.IsSpanning V e)
    (hg : IsFormGenerator X S g) {s' : Γ(P.associatedBundle V', U)}
    (h : ∀ m, formPairing B hB U s' m = 0) : s' = 0 := by
  obtain ⟨ε, -, hε⟩ := exists_formFrame B hB he hg
  refine eq_zero_of_bundlePairing_eq_zero B hB hperf he fun i =>
    (hg U le_rfl (le_firstDiag_preimage U)).1 ?_
  simp only [map_zero, zero_mul]
  exact (congrArg (_ * ·) (ConcreteCategory.congr_hom
    ((firstOver X ⊗ S).left.presheaf.map_id _) g)).trans ((hε s' i).symm.trans (h (ε i)))

/-- Over an open with frames a semilinear map to the forms is the pairing with a section. -/
theorem exists_formPairing_frame (hperf : Function.Bijective B) (he : P.IsSpanning V e)
    (hg : IsFormGenerator X S g)
    (ψ : Γ(formsModule P V, U) →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U))
    (hψ : ∀ a m, ψ (a • m) = (firstFst X ▷ S).left.appLE U _ le_rfl a * ψ m)
    (hψ₀ : ∀ m, (firstDiag X ▷ S).left.appLE _ U (le_firstDiag_preimage U) (ψ m) = 0) :
    ∃ s', ∀ m, formPairing B hB U s' m = ψ m := by
  obtain ⟨ε, hεf, hε⟩ := exists_formFrame B hB he hg
  choose a ha using fun i => ((hg U le_rfl (le_firstDiag_preimage U)).2 _).1 (hψ₀ (ε i))
  obtain ⟨s', hs'⟩ := exists_bundlePairing_eq B hB hperf he a
  have hid : ∀ i, formPairing B hB U s' (ε i) = ψ (ε i) := fun i => by
    rw [hε, hs', ← ha i]
    exact congrArg (_ * ·) (ConcreteCategory.congr_hom
      ((firstOver X ⊗ S).left.presheaf.map_id _) g).symm
  refine ⟨s', fun m => ?_⟩
  obtain ⟨b, rfl⟩ := (hεf U le_rfl).2 m
  rw [frameMap, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (formsModule P V).presheaf.map (homOfLE (le_refl U)).op (ε i) = ε i :=
    ConcreteCategory.congr_hom ((formsModule P V).presheaf.map_id _) (ε i)
  rw [hi, formPairing_smul_right, hψ, hid]

end Frame

variable (P V) in
/-- Near every point there are spanning sections and a generator of the forms. -/
def HasFormFrames : Prop :=
  ∀ x : (X ⊗ S).left, ∃ U : (X ⊗ S).left.Opens, x ∈ U ∧
    (∃ e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U), P.IsSpanning V e) ∧
    ∃ g : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U), IsFormGenerator X S g

include hB in
/-- The module of one-forms is quasi-coherent. -/
theorem isQuasicoherent_formsModule (hgood : HasFormFrames P V) :
    (formsModule P V).IsQuasicoherent := by
  refine (Scheme.Modules.isLocallyFreeOfRank_of_frames (n := Module.finrank k V)
    fun y => ?_).isVectorBundle.isQuasicoherent
  obtain ⟨U, hy, ⟨e, he⟩, g, hg⟩ := hgood y
  obtain ⟨ε, hε, -⟩ := exists_formFrame B hB he hg
  exact ⟨U, ε, hy, hε⟩

variable {W : (X ⊗ S).left.Opens}

/-- Around a point of an affine open there is a basic open with spanning sections and a
generator. -/
theorem HasFormFrames.exists_basicOpen (hgood : HasFormFrames P V) (hW : IsAffineOpen W)
    {x : (X ⊗ S).left} (hx : x ∈ W) :
    ∃ f : Γ((X ⊗ S).left, W), x ∈ (X ⊗ S).left.basicOpen f ∧
      (∃ e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, (X ⊗ S).left.basicOpen f),
        P.IsSpanning V e) ∧
      ∃ g, IsFormGenerator X S (U := (X ⊗ S).left.basicOpen f) g := by
  obtain ⟨U, hxU, ⟨e, he⟩, g, hg⟩ := hgood x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (V := U) ⟨x, hxU⟩ hx
  exact ⟨f, hxf, ⟨_, he.res hfU⟩, _, hg.res hfU⟩

attribute [local instance] Scheme.Modules.basicOpenModule

/-- The functions on the neighbourhood over a basic open as a module over those on the open. -/
@[implicit_reducible]
def basicOpenFunctions (f : Γ((X ⊗ S).left, W)) : Module Γ((X ⊗ S).left, W)
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f) :=
  Module.compHom _ ((firstFst X ▷ S).left.appLE W _
    ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f))).hom

attribute [local instance] basicOpenFunctions

omit [IsSeparated X.hom] in
/-- The inverse image of a restricted function. -/
theorem appLE_map_base {U U' : (X ⊗ S).left.Opens} (h : U' ≤ U) (a : Γ((X ⊗ S).left, U)) :
    (firstFst X ▷ S).left.appLE U' _ le_rfl ((X ⊗ S).left.presheaf.map (homOfLE h).op a) =
      (firstFst X ▷ S).left.appLE U ((firstFst X ▷ S).left ⁻¹ᵁ U')
        ((firstFst X ▷ S).left.preimage_mono h) a := by
  rw [← CategoryTheory.comp_apply, Scheme.Hom.map_appLE]

/-- The inverse image of a function on the base restricts to it on the diagonal. -/
theorem appLE_firstDiag_appLE {U U' : (X ⊗ S).left.Opens} (h : U' ≤ U)
    (a : Γ((X ⊗ S).left, U)) :
    (firstDiag X ▷ S).left.appLE _ U' (le_firstDiag_preimage U')
        ((firstFst X ▷ S).left.appLE U ((firstFst X ▷ S).left ⁻¹ᵁ U')
          ((firstFst X ▷ S).left.preimage_mono h) a) =
      (X ⊗ S).left.presheaf.map (homOfLE h).op a := by
  have key : ∀ {Y : Scheme.{u}} {m : Y ⟶ Y} (_ : m = 𝟙 Y) {W W' : Y.Opens} (e : W' ≤ m ⁻¹ᵁ W)
      (h : W' ≤ W), m.appLE W W' e = Y.presheaf.map (homOfLE h).op := by
    intro Y m hm W W' e h
    subst hm
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
    key (by rw [← Over.comp_left, firstDiag_whisker_fst]; rfl) _ h]

omit [IsSeparated X.hom] in
/-- The inverse image of a function is a unit over its basic open. -/
theorem isUnit_appLE_basicOpen (f : Γ((X ⊗ S).left, W)) :
    IsUnit ((firstFst X ▷ S).left.appLE W
      ((firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f)) f) := by
  have h := ((X ⊗ S).left.toRingedSpace.isUnit_res_basicOpen f).map
    ((firstFst X ▷ S).left.appLE ((X ⊗ S).left.basicOpen f) _ le_rfl).hom
  rw [← Scheme.Hom.map_appLE _ le_rfl (homOfLE ((X ⊗ S).left.basicOpen_le f)).op]
  exact h

include hB in
/-- **Over an affine open a section orthogonal to the forms is zero.** -/
theorem eq_zero_of_formPairing_eq_zero (hperf : Function.Bijective B) (hgood : HasFormFrames P V)
    (hW : IsAffineOpen W) {s' : Γ(P.associatedBundle V', W)}
    (h : ∀ m, formPairing B hB W s' m = 0) : s' = 0 := by
  have := isQuasicoherent_formsModule B hB hgood
  choose f hxf hspan hgen using fun x : W => hgood.exists_basicOpen hW x.2
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(P.associatedBundle V').presheaf, (P.associatedBundle V').isSheaf⟩ :
      TopCat.Sheaf Ab.{u} (X ⊗ S).left.toTopCat)
    (fun x => (X ⊗ S).left.basicOpen (f x)) W (fun x => homOfLE ((X ⊗ S).left.basicOpen_le _))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxf _⟩) s' 0 fun x => ?_
  obtain ⟨e, he⟩ := hspan x
  obtain ⟨g, hg⟩ := hgen x
  refine Eq.trans (eq_zero_of_formPairing_frame B hB hperf he hg fun y => ?_) (map_zero _).symm
  have := (formsModule P V).isLocalizedModule_resBasicOpen (f x) hW
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (f x))
    ((formsModule P V).resBasicOpen (f x)) y
  refine ((isUnit_appLE_basicOpen (f x)).pow n).mul_right_eq_zero.1 ?_
  have h1 := formPairing_map B hB ((X ⊗ S).left.basicOpen_le (f x)) s' m
  rw [h m, map_zero] at h1
  refine Eq.trans ?_ h1.symm
  refine Eq.trans ?_ (congrArg (formPairing B hB _ _) hm)
  refine Eq.trans ?_ (formPairing_smul_right B hB _ _ _).symm
  refine congrArg (· * _) ?_
  exact ((map_pow _ (f x) n).symm.trans (appLE_map_base _ _).symm)

/-- Over a basic open a semilinear map extends. -/
theorem exists_extend_basicOpen [(formsModule P V).IsQuasicoherent] (hW : IsAffineOpen W)
    (ψ : Γ(formsModule P V, W) →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W))
    (hψ : ∀ a m, ψ (a • m) = (firstFst X ▷ S).left.appLE W _ le_rfl a * ψ m)
    (hψ₀ : ∀ m, (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) (ψ m) = 0)
    (f : Γ((X ⊗ S).left, W)) :
    ∃ ψ' : Γ(formsModule P V, (X ⊗ S).left.basicOpen f) →+
        Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f),
      (∀ a m, ψ' (a • m) =
        (firstFst X ▷ S).left.appLE ((X ⊗ S).left.basicOpen f) _ le_rfl a * ψ' m) ∧
      (∀ m, (firstDiag X ▷ S).left.appLE _ ((X ⊗ S).left.basicOpen f)
        (le_firstDiag_preimage _) (ψ' m) = 0) ∧
      ∀ m, ψ' ((formsModule P V).presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op m) =
        (firstOver X ⊗ S).left.presheaf.map (homOfLE
          (show (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f ≤
            (firstFst X ▷ S).left ⁻¹ᵁ W from fun _ hx => (X ⊗ S).left.basicOpen_le f hx)).op
              (ψ m) := by
  have := (formsModule P V).isLocalizedModule_resBasicOpen f hW
  have hu := isUnit_appLE_basicOpen f
  let r := (firstOver X ⊗ S).left.presheaf.map (homOfLE
    (show (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f ≤
      (firstFst X ▷ S).left ⁻¹ᵁ W from fun _ hx => (X ⊗ S).left.basicOpen_le f hx)).op
  let g : Γ(formsModule P V, W) →ₗ[Γ((X ⊗ S).left, W)]
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f) :=
    { toFun := fun m => r (ψ m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a m => by
        rw [hψ, map_mul]
        show r _ * r (ψ m) = (firstFst X ▷ S).left.appLE W _ _ a * r (ψ m)
        rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_map] }
  have hunit : ∀ s : Submonoid.powers f, IsUnit (algebraMap Γ((X ⊗ S).left, W)
      (Module.End Γ((X ⊗ S).left, W) Γ((firstOver X ⊗ S).left,
        (firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)) s) := by
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    show Function.Bijective fun z => (firstFst X ▷ S).left.appLE W
      ((firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f)) (f ^ n) * z
    rw [map_pow]
    exact IsUnit.isUnit_iff_mulLeft_bijective.1 (hu.pow n)
  let L := IsLocalizedModule.lift (Submonoid.powers f) ((formsModule P V).resBasicOpen f) g hunit
  have hL : ∀ m, L ((formsModule P V).presheaf.map
      (homOfLE ((X ⊗ S).left.basicOpen_le f)).op m) = r (ψ m) := fun m =>
    IsLocalizedModule.lift_apply _ _ g hunit m
  have hpw : ∀ (n : ℕ) y, L (f ^ n • y) = (firstFst X ▷ S).left.appLE W _
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f)) f ^ n * L y :=
    fun n y => by
    rw [map_smul, ← map_pow]
    rfl
  refine ⟨L.toAddMonoidHom, fun a y => ?_, fun y => ?_, hL⟩
  · let := (X ⊗ S).left.presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op |>.hom.toAlgebra
    have := hW.isLocalization_basicOpen f
    obtain ⟨⟨b, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f) a
    refine (hu.pow n).mul_left_cancel ?_
    have hby : f ^ n • a • y = b • y := by
      show (X ⊗ S).left.presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op (f ^ n) • a • y =
        (X ⊗ S).left.presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op b • y
      rw [smul_smul]
      exact congrArg (· • y) ((mul_comm _ _).trans hb)
    refine (hpw n (a • y)).symm.trans ((congrArg L hby).trans ((L.map_smul b y).trans ?_))
    show (firstFst X ▷ S).left.appLE W ((firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le f)) b * L y = _
    rw [← mul_assoc, ← map_pow, ← appLE_map_base ((X ⊗ S).left.basicOpen_le f) b,
      ← appLE_map_base ((X ⊗ S).left.basicOpen_le f) (f ^ n), ← map_mul]
    refine congrArg (fun z => (firstFst X ▷ S).left.appLE _ _ le_rfl z * L y) ?_
    exact hb.symm.trans (mul_comm _ _)
  · obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers f)
      ((formsModule P V).resBasicOpen f) y
    have h1 : (firstDiag X ▷ S).left.appLE _ ((X ⊗ S).left.basicOpen f)
        (le_firstDiag_preimage _) (r (ψ m)) = 0 := by
      rw [← CategoryTheory.comp_apply, Scheme.Hom.map_appLE,
        ← Scheme.Hom.appLE_map _ (le_firstDiag_preimage W)
          (homOfLE ((X ⊗ S).left.basicOpen_le f)).op, CategoryTheory.comp_apply, hψ₀, map_zero]
    rw [← hL] at h1
    have h2 : L (f ^ n • y) = L ((formsModule P V).presheaf.map
        (homOfLE ((X ⊗ S).left.basicOpen_le f)).op m) := congrArg L hm
    rw [← h2, hpw, map_mul, map_pow] at h1
    rw [appLE_firstDiag_appLE ((X ⊗ S).left.basicOpen_le f) f] at h1
    have hf : IsUnit ((X ⊗ S).left.presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op f) :=
      (X ⊗ S).left.toRingedSpace.isUnit_res_basicOpen f
    exact (hf.pow n).mul_right_eq_zero.1 h1

include hB in
/-- Sections on two opens that pair alike with the forms of an affine open agree on their common
basic open. -/
theorem eq_of_formPairing_eq (hperf : Function.Bijective B) (hgood : HasFormFrames P V)
    [(formsModule P V).IsQuasicoherent] (hW : IsAffineOpen W) (f : Γ((X ⊗ S).left, W))
    {W₁ W₂ W' : (X ⊗ S).left.Opens} (hW' : W' = (X ⊗ S).left.basicOpen f) (h₁ : W' ≤ W₁)
    (h₂ : W' ≤ W₂) (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W) (t₁ : Γ(P.associatedBundle V', W₁))
    (t₂ : Γ(P.associatedBundle V', W₂))
    (h : ∀ m : Γ(formsModule P V, W),
      formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h₁).op t₁)
          ((formsModule P V).presheaf.map (homOfLE (h₁.trans hW₁)).op m) =
        formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h₂).op t₂)
          ((formsModule P V).presheaf.map (homOfLE (h₂.trans hW₂)).op m)) :
    (P.associatedBundle V').presheaf.map (homOfLE h₁).op t₁ =
      (P.associatedBundle V').presheaf.map (homOfLE h₂).op t₂ := by
  subst hW'
  have := (formsModule P V).isLocalizedModule_resBasicOpen f hW
  refine sub_eq_zero.1 (eq_zero_of_formPairing_eq_zero B hB hperf hgood (hW.basicOpen f)
    fun y => ?_)
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    ((formsModule P V).resBasicOpen f) y
  refine ((isUnit_appLE_basicOpen f).pow n).mul_right_eq_zero.1 ?_
  rw [← map_pow, map_sub, AddMonoidHom.sub_apply, mul_sub, sub_eq_zero]
  have hsm : ∀ s', (firstFst X ▷ S).left.appLE W
      ((firstFst X ▷ S).left ⁻¹ᵁ (X ⊗ S).left.basicOpen f)
      ((firstFst X ▷ S).left.preimage_mono ((X ⊗ S).left.basicOpen_le _)) (f ^ n) *
        formPairing B hB _ s' y = formPairing B hB _ s'
          ((formsModule P V).presheaf.map (homOfLE ((X ⊗ S).left.basicOpen_le f)).op m) :=
    fun s' => by
    refine Eq.trans ?_ (congrArg (formPairing B hB _ s') hm)
    refine Eq.trans ?_ (formPairing_smul_right B hB _ s' y).symm
    exact congrArg (· * _) (appLE_map_base _ _).symm
  rw [hsm, hsm]
  exact h m

include hB in
/-- **Over an affine open a semilinear map to the forms is the pairing with a section.** -/
theorem exists_formPairing_eq (hperf : Function.Bijective B) (hgood : HasFormFrames P V)
    (hW : IsAffineOpen W)
    (ψ : Γ(formsModule P V, W) →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W))
    (hψ : ∀ a m, ψ (a • m) = (firstFst X ▷ S).left.appLE W _ le_rfl a * ψ m)
    (hψ₀ : ∀ m, (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) (ψ m) = 0) :
    ∃ s', ∀ m, formPairing B hB W s' m = ψ m := by
  have := isQuasicoherent_formsModule B hB hgood
  choose f hxf hspan hgen using fun x : W => hgood.exists_basicOpen hW x.2
  let D := fun x => (X ⊗ S).left.basicOpen (f x)
  have hD : ∀ x, D x ≤ W := fun x => (X ⊗ S).left.basicOpen_le _
  choose ψ' hψ' hψ'₀ hψ'r using fun x => exists_extend_basicOpen hW ψ hψ hψ₀ (f x)
  choose t ht using fun x => exists_formPairing_frame B hB hperf (hspan x).choose_spec
    (hgen x).choose_spec (ψ' x) (hψ' x) (hψ'₀ x)
  -- the sections on the basic opens pair as `ψ` with the forms of `W`
  have key : ∀ (x : W) (W' : (X ⊗ S).left.Opens) (h : W' ≤ D x) m,
      formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h).op (t x))
        ((formsModule P V).presheaf.map (homOfLE (h.trans (hD x))).op m) =
      (firstOver X ⊗ S).left.presheaf.map (homOfLE
        (show (firstFst X ▷ S).left ⁻¹ᵁ W' ≤ (firstFst X ▷ S).left ⁻¹ᵁ W from
          fun _ hz => hD x (h hz))).op (ψ m) := fun x W' h m => by
    rw [show homOfLE (h.trans (hD x)) = homOfLE h ≫ homOfLE (hD x) from rfl, op_comp,
      Functor.map_comp, CategoryTheory.comp_apply, ← formPairing_map, ht, hψ'r,
      ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  let F : TopCat.Sheaf Ab.{u} (X ⊗ S).left.toTopCat :=
    ⟨(P.associatedBundle V').presheaf, (P.associatedBundle V').isSheaf⟩
  have hcompat : ∀ x y : W, F.obj.map (homOfLE (inf_le_left : D x ⊓ D y ≤ D x)).op (t x) =
      F.obj.map (homOfLE (inf_le_right : D x ⊓ D y ≤ D y)).op (t y) := fun x y =>
    eq_of_formPairing_eq B hB hperf hgood hW (f x * f y)
      (((X ⊗ S).left.basicOpen_mul _ _).symm) inf_le_left inf_le_right (hD x) (hD y) (t x) (t y)
      fun m => (key x _ inf_le_left m).trans (key y _ inf_le_right m).symm
  obtain ⟨s', hs', -⟩ := F.existsUnique_gluing' D W (fun x => homOfLE (hD x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxf _⟩) t fun x y => hcompat x y
  refine ⟨s', fun m => ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(firstOver X ⊗ S).left.presheaf, (firstOver X ⊗ S).left.IsSheaf⟩ :
      TopCat.Sheaf CommRingCat.{u} (firstOver X ⊗ S).left.toTopCat)
    (fun x => (firstFst X ▷ S).left ⁻¹ᵁ D x) _ (fun x => homOfLE fun _ hz => hD x hz)
    (fun z hz => Opens.mem_iSup.2 ⟨⟨_, hz⟩, hxf ⟨_, hz⟩⟩) _ _ fun x => ?_
  refine (formPairing_map B hB (hD x) s' m).trans ?_
  refine (congrArg (fun u => formPairing B hB (D x) u _) (hs' x)).trans ?_
  exact (ht x _).trans (hψ'r x m)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
