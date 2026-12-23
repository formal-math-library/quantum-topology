import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorStalkNatural

/-!
# Generating families of sections

A family of sections of a D-module generates it when at each point its germs span the stalk over
the functions. Two maps of D-modules that agree on a generating family are equal; generating
families pass to inverse images by `m ↦ 1 ⊗ m` and along pairings whose values generate by
`(m, n) ↦ m ⊠ n`.

## Main definitions

* `LanglandsSatake.IsGeneratedBy`

## Main results

* `LanglandsSatake.IsGeneratedBy.hom_ext`, `LanglandsSatake.IsGeneratedBy.transferPullback`,
  `LanglandsSatake.IsGeneratedBy.pairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The germs of the sections of a family span every stalk over the functions. -/
def IsGeneratedBy (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (S : Set (Σ U : X.left.Opens, DSections M U)) : Prop :=
  ∀ x : X.left, Submodule.span (X.left.presheaf.stalk x)
    {y : ↑(TopCat.Presheaf.stalk M.val.presheaf x) | ∃ (s : Σ U : X.left.Opens, DSections M U)
      (hx : x ∈ s.1), s ∈ S ∧ TopCat.Presheaf.germ M.val.presheaf s.1 x hx s.2 = y} = ⊤

/-- All sections generate. -/
theorem isGeneratedBy_univ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsGeneratedBy M Set.univ := fun x => Submodule.eq_top_iff'.2 fun y => by
  obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
  exact Submodule.subset_span ⟨⟨U, m⟩, hx, trivial, rfl⟩

/-- The germ of the product of a section by a function is the product of the germs. -/
theorem germ_functionSMul (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U : X.left.Opens} {x : X.left} (hx : x ∈ U) (a : Γ(X.left, U)) (m : DSections M U) :
    TopCat.Presheaf.germ M.val.presheaf U x hx (functionSMul M a m) =
      X.left.presheaf.germ U x hx a •
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
          TopCat.Presheaf.germ M.val.presheaf U x hx m) :=
  moduleGerm_functionSMul M hx a m

/-- A property of germs closed under the operations of a module holds for all of them when it
holds for those of a generating family. -/
theorem IsGeneratedBy.induction {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {S : Set (Σ U : X.left.Opens, DSections M U)} (h : IsGeneratedBy M S) {x : X.left}
    {A : Type u} [AddCommGroup A] [Module (X.left.presheaf.stalk x) A]
    (p : Submodule (X.left.presheaf.stalk x) A)
    (φ : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[X.left.presheaf.stalk x] A)
    (hS : ∀ s ∈ S, ∀ hx : x ∈ s.1, φ (TopCat.Presheaf.germ M.val.presheaf s.1 x hx s.2) ∈ p)
    (y : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) : φ y ∈ p := by
  have : (⊤ : Submodule (X.left.presheaf.stalk x) _) ≤ p.comap φ := by
    rw [← h x, Submodule.span_le]
    rintro _ ⟨s, hx, hs, rfl⟩
    exact hS s hs hx
  exact this Submodule.mem_top

/-- **Maps that agree on a generating family are equal.** -/
theorem IsGeneratedBy.hom_ext {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {S : Set (Σ U : X.left.Opens, DSections M U)} (h : IsGeneratedBy M S) {g g' : M ⟶ N}
    (hS : ∀ s ∈ S, g.val.app (op s.1) s.2 = g'.val.app (op s.1) s.2) : g = g' := by
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun m => ?_)))
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨N.val.presheaf, N.isSheaf⟩ W.unop _ _ fun x hx => ?_
  refine (stalkLinearMap_germ g hx m).symm.trans (Eq.trans ?_ (stalkLinearMap_germ g' hx m))
  have := h.induction (x := x) ⊥ (stalkLinearMap g x - stalkLinearMap g' x)
    (fun s hs hx => by
      rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
      exact (stalkLinearMap_germ g hx s.2).trans
        ((congrArg _ (hS s hs)).trans (stalkLinearMap_germ g' hx s.2).symm))
    (TopCat.Presheaf.germ M.val.presheaf W.unop x hx m)
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

/-- **The sections `1 ⊗ m` of a generating family generate the inverse image.** -/
theorem IsGeneratedBy.transferPullback [CharZero k] (f : X ⟶ Y) [Smooth Y.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {S : Set (Σ V : Y.left.Opens, DSections M V)} (h : IsGeneratedBy M S) :
    IsGeneratedBy (ClassicalLanglands.transferPullback f M)
      ((fun s => ⟨f.left ⁻¹ᵁ s.1, transferUnitOn f M le_rfl s.2⟩) '' S) := fun x => by
  let := (f.left.stalkMap x).hom.toAlgebra
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨z, rfl⟩ := (bijective_stalkBaseChange_transferUnit f M x).2 y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul b t =>
    refine Submodule.smul_mem _ b ?_
    have ht : t ∈ Submodule.span (Y.left.presheaf.stalk (f.left x)) _ :=
      (h (f.left x)).ge Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨s, hs₁, hs₂, rfl⟩ := ha
      exact Submodule.subset_span ⟨⟨f.left ⁻¹ᵁ s.1, transferUnitOn f M le_rfl s.2⟩, hs₁,
        ⟨s, hs₂, rfl⟩, ((transferUnit f M).stalkHom_germ x hs₁ s.2).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul r a _ ha =>
      exact Eq.subst (motive := fun v => v ∈ Submodule.span (X.left.presheaf.stalk x) _)
        ((transferUnit f M).stalkHom_smul x r a).symm (Submodule.smul_mem _ _ ha)

section Pairing

variable {p : Z ⟶ X} {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)

theorem pairing_germ_restrict {U U' : X.left.Opens} {V V' : Y.left.Opens} (hU : U' ≤ U)
    (hV : V' ≤ V) {z : Z.left} (hz' : z ∈ p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V')
    (hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) (m : DSections M U) (n : DSections N V) :
    TopCat.Presheaf.germ E.val.presheaf _ z hz'
        (φ.app U' V' (restrictDSection M hU m) (restrictDSection N hV n)) =
      TopCat.Presheaf.germ E.val.presheaf _ z hz (φ.app U V m n) := by
  rw [φ.app_restrict hU hV m n]
  exact TopCat.Presheaf.germ_res_apply E.val.presheaf _ z hz' _

/-- The germ of `m ⊠ n` only depends on the germs of `m` and `n`. -/
theorem pairing_germ_congr {U U' : X.left.Opens} {V V' : Y.left.Opens} {z : Z.left}
    (hU : p.left z ∈ U) (hU' : p.left z ∈ U') (hV : q.left z ∈ V) (hV' : q.left z ∈ V')
    {m : DSections M U} {m' : DSections M U'} {n : DSections N V} {n' : DSections N V'}
    (hm : TopCat.Presheaf.germ M.val.presheaf U (p.left z) hU m =
      TopCat.Presheaf.germ M.val.presheaf U' (p.left z) hU' m')
    (hn : TopCat.Presheaf.germ N.val.presheaf V (q.left z) hV n =
      TopCat.Presheaf.germ N.val.presheaf V' (q.left z) hV' n') :
    TopCat.Presheaf.germ E.val.presheaf (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) z ⟨hU, hV⟩ (φ.app U V m n) =
      TopCat.Presheaf.germ E.val.presheaf (p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V') z ⟨hU', hV'⟩
        (φ.app U' V' m' n') := by
  obtain ⟨A, hA, iA, jA, eA⟩ := TopCat.Presheaf.germ_eq M.val.presheaf _ hU hU' m m' hm
  obtain ⟨B, hB, iB, jB, eB⟩ := TopCat.Presheaf.germ_eq N.val.presheaf _ hV hV' n n' hn
  rw [← pairing_germ_restrict φ iA.le iB.le (z := z) ⟨hA, hB⟩ ⟨hU, hV⟩ m n,
    ← pairing_germ_restrict φ jA.le jB.le (z := z) ⟨hA, hB⟩ ⟨hU', hV'⟩ m' n']
  exact congrArg (TopCat.Presheaf.germ E.val.presheaf _ z _)
    ((congrArg (fun a => φ.app A B a (restrictDSection N iB.le n)) eA).trans
      (congrArg (φ.app A B _) eB))

/-- The germ of `m ⊠ n` as a function of the germs. -/
def germPairing (z : Z.left) (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    ↑(TopCat.Presheaf.stalk E.val.presheaf z) :=
  let hm := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  let hn := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  TopCat.Presheaf.germ E.val.presheaf (p.left ⁻¹ᵁ hm.choose ⊓ q.left ⁻¹ᵁ hn.choose) z
    ⟨hm.choose_spec.choose, hn.choose_spec.choose⟩
      (φ.app _ _ hm.choose_spec.choose_spec.choose hn.choose_spec.choose_spec.choose)

theorem germPairing_germ {U : X.left.Opens} {V : Y.left.Opens} {z : Z.left} (hU : p.left z ∈ U)
    (hV : q.left z ∈ V) (m : DSections M U) (n : DSections N V) :
    germPairing φ z (TopCat.Presheaf.germ M.val.presheaf U _ hU m)
        (TopCat.Presheaf.germ N.val.presheaf V _ hV n) =
      TopCat.Presheaf.germ E.val.presheaf (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) z ⟨hU, hV⟩
        (φ.app U V m n) :=
  let hm := TopCat.Presheaf.exists_germ_eq M.val.presheaf
    (TopCat.Presheaf.germ M.val.presheaf U (p.left z) hU m)
  let hn := TopCat.Presheaf.exists_germ_eq N.val.presheaf
    (TopCat.Presheaf.germ N.val.presheaf V (q.left z) hV n)
  pairing_germ_congr φ _ _ _ _ hm.choose_spec.choose_spec.choose_spec
    hn.choose_spec.choose_spec.choose_spec

theorem germPairing_add_left (z : Z.left)
    (a a' : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    germPairing φ z (a + a') b = germPairing φ z a b + germPairing φ z a' b := by
  obtain ⟨U₁, h₁, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  obtain ⟨U₂, h₂, m', rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a'
  obtain ⟨V, hV, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  have h : p.left z ∈ U₁ ⊓ U₂ := ⟨h₁, h₂⟩
  rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
      (p.left z) h m,
    ← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      (p.left z) h m', ← map_add]
  refine (germPairing_germ φ h hV _ n).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (germPairing_germ φ h hV _ n) (germPairing_germ φ h hV _ n)).symm)
  refine Eq.trans ?_ (map_add _ _ _)
  exact congrArg (TopCat.Presheaf.germ E.val.presheaf _ z _)
    (DFunLike.congr_fun (map_add (φ.app (U₁ ⊓ U₂) V) _ _) n)

theorem germPairing_add_right (z : Z.left) (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b b' : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    germPairing φ z a (b + b') = germPairing φ z a b + germPairing φ z a b' := by
  obtain ⟨U, hU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  obtain ⟨V₁, h₁, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  obtain ⟨V₂, h₂, n', rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b'
  have h : q.left z ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
  rw [← TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁))
      (q.left z) h n,
    ← TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂))
      (q.left z) h n', ← map_add]
  refine (germPairing_germ φ hU h m _).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (germPairing_germ φ hU h m _) (germPairing_germ φ hU h m _)).symm)
  refine Eq.trans ?_ (map_add _ _ _)
  exact congrArg (TopCat.Presheaf.germ E.val.presheaf _ z _) (map_add (φ.app U (V₁ ⊓ V₂) m) _ _)

theorem germPairing_smul_left (z : Z.left) (r : X.left.presheaf.stalk (p.left z))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    germPairing φ z (r • a) b = p.left.stalkMap z r • germPairing φ z a b := by
  obtain ⟨U₁, h₁, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
  obtain ⟨U₂, h₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  obtain ⟨V, hV, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  have h : p.left z ∈ U₁ ⊓ U₂ := ⟨h₁, h₂⟩
  rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
      (p.left z) h s,
    ← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      (p.left z) h m]
  refine (congrArg (germPairing φ z · _) (germ_functionSMul M h _ _).symm).trans ?_
  refine (germPairing_germ φ h hV _ _).trans ?_
  refine (congrArg _ (φ.app_smul_left _ _ _ _ _)).trans ((germ_functionSMul E _ _ _).trans ?_)
  refine congrArg₂ (· • ·) ?_ (germPairing_germ φ h hV _ _).symm
  refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply p.left (U₁ ⊓ U₂) z h _).symm
  exact TopCat.Presheaf.germ_res_apply Z.left.presheaf _ z _ _

theorem germPairing_smul_right (z : Z.left) (r : Y.left.presheaf.stalk (q.left z))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf (p.left z)))
    (b : ↑(TopCat.Presheaf.stalk N.val.presheaf (q.left z))) :
    germPairing φ z a (r • b) = q.left.stalkMap z r • germPairing φ z a b := by
  obtain ⟨V₁, h₁, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf r
  obtain ⟨V₂, h₂, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  obtain ⟨U, hU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  have h : q.left z ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
  rw [← TopCat.Presheaf.germ_res_apply Y.left.presheaf (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁))
      (q.left z) h s,
    ← TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂))
      (q.left z) h n]
  refine (congrArg (germPairing φ z _) (germ_functionSMul N h _ _).symm).trans ?_
  refine (germPairing_germ φ hU h _ _).trans ?_
  refine (congrArg _ (φ.app_smul_right _ _ _ _ _)).trans ((germ_functionSMul E _ _ _).trans ?_)
  refine congrArg₂ (· • ·) ?_ (germPairing_germ φ hU h _ _).symm
  refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply q.left (V₁ ⊓ V₂) z h _).symm
  exact TopCat.Presheaf.germ_res_apply Z.left.presheaf _ z _ _

/-- The values of a pairing on two families of sections. -/
def pairingSections (S : Set (Σ U : X.left.Opens, DSections M U))
    (T : Set (Σ V : Y.left.Opens, DSections N V)) : Set (Σ W : Z.left.Opens, DSections E W) :=
  Set.image2 (fun (s : Σ U : X.left.Opens, DSections M U) (t : Σ V : Y.left.Opens, DSections N V) =>
    ⟨p.left ⁻¹ᵁ s.1 ⊓ q.left ⁻¹ᵁ t.1, φ.app s.1 t.1 s.2 t.2⟩) S T

/-- **When the values of a pairing generate, those on two generating families already do.** -/
theorem IsGeneratedBy.pairing {S : Set (Σ U : X.left.Opens, DSections M U)}
    {T : Set (Σ V : Y.left.Opens, DSections N V)} (hS : IsGeneratedBy M S)
    (hT : IsGeneratedBy N T)
    (hφ : IsGeneratedBy E (pairingSections φ Set.univ Set.univ)) :
    IsGeneratedBy E (pairingSections φ S T) := fun z => by
  rw [eq_top_iff, ← hφ z, Submodule.span_le]
  rintro _ ⟨_, hz, ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, ← germPairing_germ φ hz.1 hz.2]
  generalize TopCat.Presheaf.germ M.val.presheaf U (p.left z) hz.1 m = a
  generalize TopCat.Presheaf.germ N.val.presheaf V (q.left z) hz.2 n = b
  have ha : a ∈ Submodule.span (X.left.presheaf.stalk (p.left z)) _ :=
    (hS (p.left z)).ge Submodule.mem_top
  induction ha using Submodule.span_induction generalizing b with
  | zero =>
    have e : germPairing φ z 0 b = 0 :=
      (AddMonoidHom.mk' (germPairing φ z · b) fun _ _ => germPairing_add_left φ z _ _ b).map_zero
    rw [e]
    exact zero_mem _
  | add a a' _ _ h h' => rw [germPairing_add_left]; exact add_mem (h b) (h' b)
  | smul r a _ h => rw [germPairing_smul_left]; exact Submodule.smul_mem _ _ (h b)
  | mem a ha =>
    obtain ⟨s, hs, hsS, rfl⟩ := ha
    have hb : b ∈ Submodule.span (Y.left.presheaf.stalk (q.left z)) _ :=
      (hT (q.left z)).ge Submodule.mem_top
    induction hb using Submodule.span_induction with
    | zero =>
      have e : germPairing φ z (TopCat.Presheaf.germ M.val.presheaf s.1 _ hs s.2) 0 = 0 :=
        (AddMonoidHom.mk' (germPairing φ z _) fun _ _ => germPairing_add_right φ z _ _ _).map_zero
      rw [e]
      exact zero_mem _
    | add b b' _ _ h h' => rw [germPairing_add_right]; exact add_mem h h'
    | smul r b _ h => rw [germPairing_smul_right]; exact Submodule.smul_mem _ _ h
    | mem b hb =>
      obtain ⟨t, ht, htT, rfl⟩ := hb
      exact Submodule.subset_span ⟨⟨p.left ⁻¹ᵁ s.1 ⊓ q.left ⁻¹ᵁ t.1, φ.app s.1 t.1 s.2 t.2⟩,
        ⟨hs, ht⟩, ⟨s, hsS, t, htT, rfl⟩,
        (germPairing_germ φ hs ht s.2 t.2).symm⟩

end Pairing

end SatakePackage.LanglandsSatake

end
