import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalk
import Canon.Lemmas.LanglandsSatake.Kunneth.KilledSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.ChartSurjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.LocalisingCriterion

/-!
# Homomorphisms out of the transfer bimodule into a module extended from a chart

For a module extended from a chart of `f` the sections over `V` of `Hom(D_{X→Y}, M)` are those of
`M` over the part of the chart above `V` killed by the derivations along the fibres, through the
value at the pullback of functions. This is linear over the functions of the base, so for a
quasi-coherent `M` it is quasi-coherent.

## Main results

* `LanglandsSatake.homValue`, `LanglandsSatake.exists_homValue_eq`
* `LanglandsSatake.isLocalizingOn_sheafHom_chart`,
  `LanglandsSatake.isQuasicoherentDModule_sheafHom_chart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Generic

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- The sections of a sheaf of modules on a space. -/
abbrev Sec (N : SheafOfModules.{u} S) (U : Opens X) : Type u := N.val.obj (op U)

variable (T : RelativeBimodule f S.obj R.obj) {D : Opens X} (e : T.carrier.obj (op D))
  (N : SheafOfModules.{u} S)

/-- The value at `e`, on the part of `D` above `V`, of a homomorphism over `V`. -/
def homValue (V : Opens Y) : Sec (T.sheafHom.obj N) V →+ Sec N (D ⊓ (Opens.map f).obj V) :=
  AddMonoidHom.mk' (fun φ : T.homSections N.val V =>
    φ.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩ (T.res (homOfLE inf_le_left) e)) fun _ _ => rfl

/-- The value commutes with restriction. -/
theorem homValue_res {V V' : Opens Y} (h : V' ≤ V) (φ : Sec (T.sheafHom.obj N) V) :
    homValue T e N V' (resHom (T.sheafHom.obj N) h φ) =
      resHom N (inf_le_inf_left D ((Opens.map f).map (homOfLE h)).le) (homValue T e N V φ) := by
  let φ' : T.homSections N.val V := φ
  refine Eq.trans ?_ (φ'.2 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩
    ⟨D ⊓ (Opens.map f).obj V', inf_le_right.trans ((Opens.map f).map (homOfLE h)).le⟩
    (homOfLE (inf_le_inf_left D ((Opens.map f).map (homOfLE h)).le)) _)
  exact congrArg (φ'.1 ⟨D ⊓ (Opens.map f).obj V', _⟩) (T.res_comp _ _ e)

/-- A section of the ring acts on the value as it does on `e`. -/
theorem homValue_smul {V : Opens Y} {r : R.obj.obj (op V)}
    {s : S.obj.obj (op (D ⊓ (Opens.map f).obj V))}
    (h : T.act inf_le_right (MulOpposite.op r) (T.res (homOfLE inf_le_left) e) =
      s • T.res (homOfLE (inf_le_left : D ⊓ (Opens.map f).obj V ≤ D)) e)
    (φ : Sec (T.sheafHom.obj N) V) :
    homValue T e N V (r • φ) = s • homValue T e N V φ :=
  let φ' : T.homSections N.val V := φ
  (congrArg (φ'.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩) h).trans (map_smul _ _ _)

/-- The value is that of the homomorphism into the extension. -/
theorem evalExtended_unit (V : Opens Y) (φ : Sec (T.sheafHom.obj N) V) :
    evalExtended T e N (V := V) (inf_le_left : D ⊓ (Opens.map f).obj V ≤ D)
        ((T.sheafHom.map ((extendFromOpenUnit D S).app N)).val.app (op V) φ) =
      homValue T e N V φ := by
  let φ' : T.homSections N.val V := φ
  exact (resHom_resHom N _ _ (φ'.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩
    (T.res (homOfLE inf_le_left) e))).trans (resHom_self N _ _)

/-- Composition with a map bijective on the opens above `V` is bijective over `V`. -/
theorem bijective_sheafHom_map {N' : SheafOfModules.{u} S} (η : N ⟶ N') {V : Opens Y}
    (h : ∀ W : Opens X, W ≤ (Opens.map f).obj V → Function.Bijective (η.val.app (op W))) :
    Function.Bijective ((T.sheafHom.map η).val.app (op V)) := by
  refine ⟨fun φ ψ hφψ => T.homSections_ext fun W t =>
    (h W.1 W.2).1 (congrArg (fun χ : T.homSections N'.val V => χ.1 W t) hφψ),
    fun (χ : T.homSections N'.val V) => ?_⟩
  let e (W : RelativeBimodule.Inside f V) :=
    LinearEquiv.ofBijective (η.val.app (op W.1)).hom (h W.1 W.2)
  refine ⟨(⟨fun W => (e W).symm.toLinearMap.comp (χ.1 W), fun W W' i t => ?_⟩ :
    T.homSections N.val V), T.homSections_ext fun W t => (e W).apply_symm_apply _⟩
  apply (h W'.1 W'.2).1
  refine ((e W').apply_symm_apply _).trans ((χ.2 W W' i t).trans ?_)
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply η.val i.op ((e W).symm (χ.1 W t))).symm
  exact congrArg (N'.val.map i.op) ((e W).apply_symm_apply _).symm

variable {e} (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf) {d : ℕ}
  {a : Fin d → S.obj.obj (op D)} (hP : IsPresentedBy (T.overInverseImage hT) e a)

include hP

/-- The value is killed by the relations of `e`. -/
theorem homValue_mem (V : Opens Y) (φ : Sec (T.sheafHom.obj N) V) :
    homValue T e N V φ ∈ killedSections N a (inf_le_left : D ⊓ (Opens.map f).obj V ≤ _) :=
  evalExtended_unit T e N V φ ▸ evalExtended_mem T N _ hT hP _

variable {V : Opens Y} (hc : ∀ W : Opens X, W ≤ (Opens.map f).obj V →
  Function.Bijective (((extendFromOpenUnit D S).app N).val.app (op W)))

include hc

/-- A homomorphism into a module extended from `D` above `V` is determined by its value. -/
theorem injective_homValue : Function.Injective (homValue T e N V) := by
  intro φ ψ h
  have h' := injective_evalExtended T N _ hT hP
    (((evalExtended_unit T e N V φ).trans h).trans (evalExtended_unit T e N V ψ).symm)
  exact (bijective_sheafHom_map T N _ hc).1 h'

/-- Every killed section is a value. -/
theorem exists_homValue_eq {s : Sec N (D ⊓ (Opens.map f).obj V)}
    (hs : s ∈ killedSections N a (inf_le_left : D ⊓ (Opens.map f).obj V ≤ _)) :
    ∃ φ, homValue T e N V φ = s := by
  obtain ⟨ψ, rfl⟩ := exists_evalExtended_eq T N _ hT hP hs
  obtain ⟨φ, rfl⟩ := (bijective_sheafHom_map T N _ hc).2 ψ
  exact ⟨φ, (evalExtended_unit T e N V φ).symm⟩

omit hc hP hT

/-- A section killed by operators becomes, after multiplication by a power of an inverted element
commuting with them, the restriction of a killed section. -/
theorem IsInvertedOn.exists_killed_lift {U V : Opens X} {h : V ≤ U} {c : S.obj.obj (op U)}
    (hN : IsInvertedOn N h c) {a : Fin d → S.obj.obj (op U)} (hc : ∀ l, Commute c (a l))
    {s : Sec N V} (hs : ∀ l, resRing S h (a l) • s = 0) :
    ∃ (n : ℕ) (t : Sec N U), (∀ l, a l • t = 0) ∧ resHom N h t = resRing S h c ^ n • s := by
  obtain ⟨n, t, ht⟩ := hN.exists_lift s
  have htor : ∀ l, ∃ m : ℕ, c ^ m • a l • t = 0 := fun l => hN.exists_torsion (a l • t) (by
    refine (resHom_smul N h (a l) t).trans ?_
    rw [ht, smul_smul]
    refine (congrArg (· • s) (((hc l).map (resRing S h)).pow_left n).symm.eq).trans ?_
    exact (mul_smul _ _ _).trans ((congrArg _ (hs l)).trans (smul_zero _)))
  choose m hm using htor
  refine ⟨(∑ l, m l) + n, c ^ (∑ l, m l) • t, fun l => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [smul_smul, ← ((hc l).pow_left _).eq, mul_smul, show ∑ l, m l = p + m l by omega, pow_add,
      mul_smul, hm l, smul_zero]
  · refine (resHom_smul N h _ t).trans ?_
    rw [ht, smul_smul, pow_add]
    exact congrArg (fun q => (q * resRing S h c ^ n) • s) (map_pow (resRing S h) c _)

/-- An additive map intertwining two elements intertwines their powers. -/
theorem map_pow_smul {A B M N : Type*} [Monoid A] [Monoid B] [AddMonoid M] [AddMonoid N]
    [MulAction A M] [MulAction B N] (χ : M →+ N) {b : A} {c : B}
    (h : ∀ φ, χ (b • φ) = c • χ φ) (n : ℕ) (φ : M) : χ (b ^ n • φ) = c ^ n • χ φ := by
  induction n generalizing φ with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, ih, h, pow_succ, mul_smul]

/-- A module on the base whose sections are those of a module on the parts of an open killed by
operators localises where that module does, for elements acting in the same way. -/
theorem isInvertedOn_of_killed {G : SheafOfModules.{u} R}
    (χ : ∀ V : Opens Y, Sec G V →+ Sec N (D ⊓ (Opens.map f).obj V))
    (hres : ∀ {V V' : Opens Y} (h : V' ≤ V) (φ : Sec G V), χ V' (resHom G h φ) =
      resHom N (inf_le_inf_left D ((Opens.map f).map (homOfLE h)).le) (χ V φ))
    (hmem : ∀ V φ, χ V φ ∈ killedSections N a (inf_le_left : D ⊓ (Opens.map f).obj V ≤ D))
    {V V' : Opens Y} (h : V' ≤ V) (hinj : ∀ V' ≤ V, Function.Injective (χ V'))
    (hex : ∀ s ∈ killedSections N a (inf_le_left : D ⊓ (Opens.map f).obj V ≤ D), ∃ φ, χ V φ = s)
    {b : R.obj.obj (op V)} {c : S.obj.obj (op (D ⊓ (Opens.map f).obj V))}
    (hN : IsInvertedOn N (inf_le_inf_left D ((Opens.map f).map (homOfLE h)).le) c)
    (hc : ∀ l, Commute c (resElts S a inf_le_left l)) (hb : ∀ φ, χ V (b • φ) = c • χ V φ)
    {b' : R.obj.obj (op V')} {c' : S.obj.obj (op (D ⊓ (Opens.map f).obj V'))}
    (hb' : ∀ φ, χ V' (b' • φ) = c' • χ V' φ) (hbb' : resRing R h b = b')
    (hcc' : resRing S (inf_le_inf_left D ((Opens.map f).map (homOfLE h)).le) c = c') :
    IsInvertedOn G h b where
  exists_lift s := by
    obtain ⟨n, t, htk, ht⟩ := hN.exists_killed_lift N hc (s := χ V' s) fun l =>
      (congrArg (· • χ V' s) (resRing_resRing S _ _ (a l))).trans
        ((mem_killedSections N _).1 (hmem V' s) l)
    obtain ⟨φ, rfl⟩ := hex t ((mem_killedSections N _).2 htk)
    refine ⟨n, φ, hinj V' h ((hres h φ).trans (ht.trans ?_))⟩
    rw [hcc', hbb']
    exact (map_pow_smul (χ V') hb' n s).symm
  exists_torsion t ht := by
    obtain ⟨n, hn⟩ := hN.exists_torsion (χ V t)
      ((hres h t).symm.trans ((congrArg (χ V') ht).trans (map_zero _)))
    exact ⟨n, hinj V le_rfl ((map_pow_smul (χ V) hb n t).trans (hn.trans (map_zero _).symm))⟩

end Generic

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

variable {f : X ⟶ Y} {d : ℕ} (c : FibreChart f d)

/-- Functions on the base act on the value on a chart through their pullbacks. -/
theorem homValue_smul_chart (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : Y.left.Opens) (b : Γ(Y.left, V)) (φ : Sec ((transferBimodule f).sheafHom.obj M) V) :
    homValue (transferBimodule f) (pullbackOperator f c.source) M V (functionRingHom Y V b • φ) =
      functionRingHom X (c.source ⊓ f.left ⁻¹ᵁ V) (pullbackSections f inf_le_right b) •
        homValue (transferBimodule f) (pullbackOperator f c.source) M V φ :=
  homValue_smul (transferBimodule f) _ M
    (transferPrecompose_mulOn_pullbackOperator f (inf_le_right : c.source ⊓ f.left ⁻¹ᵁ V ≤ _) b) φ

variable [CharZero k] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} [IsSeparated Y.hom]

/-- For a quasi-coherent module extended from a chart above an affine open, the homomorphisms out
of the transfer bimodule localise there. -/
theorem isLocalizingOn_sheafHom_chart {V : Y.left.Opens} (hc : ∀ W : X.left.Opens,
      W ≤ f.left ⁻¹ᵁ V → Function.Bijective
        (((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M).val.app (op W)))
    (hV : IsAffineOpen V) (hM : isQuasicoherentDModule X M) :
    ((forgetAction Y).obj ((transferBimodule f).sheafHom.obj M)).IsLocalizingOn V := by
  have : Y.left.IsSeparated := ⟨by rw [← terminal.comp_from Y.hom]; infer_instance⟩
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  obtain ⟨hT, hP⟩ := exists_isPresentedBy_transferBimodule f
  have hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target) :=
    fun x hx => ⟨hx.2, c.source_le hx.1⟩
  refine isLocalizingOn_of_isInvertedOn fun g => isInvertedOn_of_killed M
    (homValue (transferBimodule f) (pullbackOperator f c.source) M) (homValue_res _ _ M)
    (homValue_mem _ M _ (hP c)) (Y.left.basicOpen_le g)
    (fun V' h => injective_homValue _ M _ (hP c) fun W hW =>
      hc W (hW.trans (f.left.preimage_mono h)))
    (fun s hs => exists_homValue_eq _ M _ (hP c) hc hs)
    (isInvertedOn_functionRingHom (Scheme.Modules.isLocalizingOn_of_isAffineOpen
      (isAffineOpen_source_inf_preimage c hV)) ?_ _) (fun l => ?_) (homValue_smul_chart c M V g)
    (homValue_smul_chart c M _ _) (resRing_functionRingHom _ g)
    ((resRing_functionRingHom _ _).trans (congrArg _ ((restrict_pullbackSections f _ _ g).trans
      (pullbackSections_restrict f _ (Y.left.basicOpen_le g) g))))
  · exact (le_antisymm (inf_le_inf_right _ inf_le_left)
      (le_inf (inf_le_inf_left _ (f.left.preimage_mono (Y.left.basicOpen_le g)))
        inf_le_right)).symm.trans
          (Scheme.basicOpen_appLE f.left (c.source ⊓ f.left ⁻¹ᵁ V) V inf_le_right g).symm
  · rw [show pullbackSections f inf_le_right g =
        pullbackSections f hle (restrictSections Y inf_le_left g) from
      pullbackSections_restrict f hle inf_le_left g]
    exact commute_functionRingHom_ops_res c hV hle _ l

include c in
/-- **Quasi-coherence.** For a quasi-coherent module extended from a chart, the homomorphisms out
of the transfer bimodule form a quasi-coherent module. -/
theorem isQuasicoherentDModule_sheafHom_chart
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule Y ((transferBimodule f).sheafHom.obj M) :=
  (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn _).2 fun _ hV =>
    isLocalizingOn_sheafHom_chart c (fun W _ => ConcreteCategory.bijective_of_isIso
      ((sectionsAt W).map ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)))
      hV hM

end SatakePackage.LanglandsSatake

end
