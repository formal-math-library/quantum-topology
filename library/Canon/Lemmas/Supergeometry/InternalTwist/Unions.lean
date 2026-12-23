import Canon.Lemmas.Supergeometry.GermMaps
import Canon.Lemmas.Supergeometry.Line.ObjectMaps

/-!
# Disjoint unions of bordisms are coproducts
-/

open TopologicalSpace Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {S' S : Supermanifold.{0}} {r : Hom S S'}

theorem Germ.comp_comp_eq {K L M N P Q : Supermanifold.{0}} {A : Set K.space} {B : Set L.space}
    {C : Set M.space} {D : Set N.space} {E : Set P.space} {F : Set Q.space} {s : Germ A B}
    {x : Germ B C} {t : Germ A C} (e₁ : x.comp s = t) {i : Germ C F} {j : Germ A D} {v : Germ D F}
    (e₂ : i.comp t = v.comp j) {u : Germ D E} {χ : Germ E F} (e₃ : χ.comp u = v) {k : Germ B E}
    (e₄ : k.comp s = u.comp j) : (i.comp x).comp s = (χ.comp k).comp s := by
  rw [comp_assoc, e₁, e₂, ← e₃, comp_assoc, comp_assoc, e₄]

/-- A germ, as one to its image. -/
theorem LineFamily.IsIsometricGerm.exists_corestrict {Y' Y : LineFamily S} {A : Set Y'.total.space}
    {B : Set Y.total.space} {g : Germ A B} (h : IsIsometricGerm (.id S) Y' Y g) :
    ∃ g' : Germ A (Subtype.val '' range g.toFun), IsIsometricGerm (.id S) Y' Y g' ∧
      (Germ.ofSubset (Subtype.coe_image_subset _ _)).comp g' = g ∧
        ∀ a, (g'.toFun a).1 = g.toFun a := by
  obtain ⟨κ, rfl, hκ⟩ := h
  refine ⟨Quot.mk _ ⟨κ.1, κ.2.1, ?_⟩, ⟨_, rfl, hκ⟩, Germ.ofSubset_comp_mk _ _, fun a => rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, ⟨⟨a.1, ha⟩, rfl⟩, rfl⟩

/-- Isometric germs along two disjoint closed sets are the restrictions of one along their union. -/
theorem LineFamily.exists_isometricGerm {Y : LineFamily S} {Z : LineFamily S'}
    {B : Bool → Set Y.total.space} (hB : ∀ i, IsClosed (B i)) (hd : Disjoint (B false) (B true))
    {C : Set Z.total.space} {h : ∀ i, Germ (B i) C} (hh : ∀ i, IsIsometricGerm r Y Z (h i)) :
    ∃ φ : Germ (⋃ i, B i) C, IsIsometricGerm r Y Z φ ∧
      ∀ i, φ.comp (.ofSubset (subset_iUnion B i)) = h i := by
  choose κ hκ hi using hh
  obtain ⟨V, hV, hBV, hVV⟩ : ∃ V : Bool → Set Y.total.space, (∀ i, IsOpen (V i)) ∧
      (∀ i, B i ⊆ V i) ∧ Disjoint (V false) (V true) := by
    obtain ⟨V, V', hV, hV', hBV, hBV', h⟩ := normal_separation (hB false) (hB true) hd
    exact ⟨Bool.rec V V', Bool.forall_bool.2 ⟨hV, hV'⟩, Bool.forall_bool.2 ⟨hBV, hBV'⟩, h⟩
  let U (i) : Opens Y.total.space := (κ i).1.domain ⊓ ⟨V i, hV i⟩
  let a (i) : Isometry (.id S) (Y.sub (U i)) (Y.sub (iSup U)) :=
    (Y.subIncl (U i)).lift fun w => le_iSup U i w.2
  have ha : IsCoproduct fun i => (a i).map := by
    refine ⟨fun i => (a i).isOpenEmbeddingOn fun x y e =>
      Subtype.ext (congrArg (fun z => z.1) e), ?_, fun y => ?_⟩
    · have hne (x : U false) (y : U true) : x.1 ≠ y.1 := fun e =>
        disjoint_left.1 hVV x.2.2 (e ▸ y.2.2)
      rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ e
      · exact congrArg _ (Subtype.ext (congrArg (fun z => z.1) e))
      · exact (hne x y (congrArg (fun z => z.1) e)).elim
      · exact (hne y x (congrArg (fun z => z.1) e).symm).elim
      · exact congrArg _ (Subtype.ext (congrArg (fun z => z.1) e))
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 y.2
      exact ⟨⟨i, y.1, hi⟩, rfl⟩
  obtain ⟨s, hs⟩ := ha.exists_isometry fun i => (hi i).restrict (inf_le_left : U i ≤ _)
  have hBU (i) : B i ⊆ U i := fun y hy => ⟨(κ i).2.1 hy, hBV i hy⟩
  refine ⟨Quot.mk _ ⟨⟨iSup U, s.map⟩, iUnion_subset fun i => (hBU i).trans (le_iSup U i), ?_⟩,
    ⟨_, rfl, s.isIsometry_sub⟩, fun i => ?_⟩
  · rintro _ ⟨⟨y, hy⟩, hyB, rfl⟩
    obtain ⟨i, hyi⟩ := mem_iUnion.1 hyB
    have h : (κ i).1.map ⟨y, (κ i).2.1 hyi⟩ ∈ C := (κ i).2.2 ⟨_, hyi, rfl⟩
    have e := congrArg (fun k : Hom (Y.total.sub (U i)) Z.total => k ⟨y, hBU i hyi⟩) (hs i)
    exact (congrArg (· ∈ C) e).mpr h
  · rw [hκ i]
    exact (Germ.mk_comp_ofSubset _ _).trans
      (Quot.sound ⟨U i, le_iSup U i, inf_le_left, hBU i, hs i⟩)

theorem LineFamily.existsUnique_isometricGerm_family {Y' : Bool → LineFamily S} {Y : LineFamily S}
    {A : ∀ i, Set (Y' i).total.space} {B : Set Y.total.space} {g : ∀ i, Germ (A i) B}
    (hg : ∀ i, IsIsometricGerm (.id S) (Y' i) Y (g i))
    (hp : ∀ i, IsProperMap fun x : A i => (Y' i).proj x.1)
    (hb : Function.Bijective (Sum.elim (g false).toFun (g true).toFun)) {Z : LineFamily S'}
    {C : Set Z.total.space} {h : ∀ i, Germ (A i) C} (hh : ∀ i, IsIsometricGerm r (Y' i) Z (h i)) :
    ∃! φ : Germ B C, IsIsometricGerm r Y Z φ ∧ ∀ i, φ.comp (g i) = h i := by
  choose g' hg' e hv using fun i => (hg i).exists_corestrict
  have hi (i) : Function.Injective (g i).toFun := by
    cases i
    exacts [fun x y e => Sum.inl_injective (hb.1 (a₁ := .inl x) (a₂ := .inl y) e),
      fun x y e => Sum.inr_injective (hb.1 (a₁ := .inr x) (a₂ := .inr y) e)]
  choose ψ hψ e₁ e₂ using fun i => (hg' i).exists_inverse (hp i)
    ⟨fun x y k => hi i (Subtype.ext ((hv i x).symm.trans
      ((congrArg Subtype.val k).trans (hv i y)))), by
        rintro ⟨_, _, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, Subtype.ext (hv i a)⟩⟩
  have hc (i) : IsClosed (Subtype.val '' range (g i).toFun) := by
    rw [← range_comp]
    refine (isProperMap_of_comp_of_t2 (continuous_subtype_val.comp (g i).continuous_toFun)
      Y.proj.toContinuousMap.continuous ?_).isClosedMap.isClosed_range
    exact (congrArg IsProperMap (funext fun x => (hg i).proj_toFun x)).mpr (hp i)
  have hd : Disjoint (Subtype.val '' range (g false).toFun)
      (Subtype.val '' range (g true).toFun) := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, e⟩
    cases hb.1 (a₁ := .inr b) (a₂ := .inl a) (Subtype.ext e)
  have hB : B ⊆ ⋃ i, Subtype.val '' range (g i).toFun := fun y hy => by
    obtain ⟨a | a, ha⟩ := hb.2 ⟨y, hy⟩
    exacts [mem_iUnion.2 ⟨false, _, ⟨a, rfl⟩, congrArg Subtype.val ha⟩,
      mem_iUnion.2 ⟨true, _, ⟨a, rfl⟩, congrArg Subtype.val ha⟩]
  obtain ⟨φ, hφ, k⟩ := exists_isometricGerm hc hd fun i => (hh i).comp (hψ i)
  have key (i) : (φ.comp (.ofSubset hB)).comp (g i) = h i := by
    have c := Subtype.coe_image_subset B (range (g i).toFun)
    calc (φ.comp (.ofSubset hB)).comp (g i)
        = (φ.comp (.ofSubset hB)).comp ((Germ.ofSubset c).comp (g' i)) := congrArg _ (e i).symm
      _ = (φ.comp ((Germ.ofSubset hB).comp (.ofSubset c))).comp (g' i) := by
        simp only [Germ.comp_assoc]
      _ = (φ.comp (.ofSubset _)).comp (g' i) := by rw [Germ.ofSubset_comp_ofSubset]
      _ = h i := by rw [k, Germ.comp_assoc, e₂, Germ.comp_id]
  refine ⟨φ.comp (.ofSubset hB), ⟨IsIsometricGerm.comp (f := r) (f' := .id S) (Y' := Y) hφ
    ⟨_, rfl, Y.isIsometry_id⟩, key⟩, fun χ hχ => Germ.ext_of_cover (hg false) (hg true)
      (fun y => ?_) ((hχ.2 _).trans (key _).symm) ((hχ.2 _).trans (key _).symm)⟩
  obtain ⟨a | a, ha⟩ := hb.2 y
  exacts [.inl ⟨a, ha⟩, .inr ⟨a, ha⟩]

/-- **A disjoint union is a coproduct** for the germs of isometries. -/
theorem LineFamily.existsUnique_isometricGerm {Y₁ Y₂ Y : LineFamily S} {Z : LineFamily S'}
    {A₁ : Set Y₁.total.space} {A₂ : Set Y₂.total.space} {B : Set Y.total.space}
    {C : Set Z.total.space} {g₁ : Germ A₁ B} {g₂ : Germ A₂ B}
    (hg₁ : IsIsometricGerm (.id S) Y₁ Y g₁) (hg₂ : IsIsometricGerm (.id S) Y₂ Y g₂)
    (hp₁ : IsProperMap fun x : A₁ => Y₁.proj x.1) (hp₂ : IsProperMap fun x : A₂ => Y₂.proj x.1)
    (hb : Function.Bijective (Sum.elim g₁.toFun g₂.toFun)) {h₁ : Germ A₁ C} {h₂ : Germ A₂ C}
    (hh₁ : IsIsometricGerm r Y₁ Z h₁) (hh₂ : IsIsometricGerm r Y₂ Z h₂) :
    ∃! φ : Germ B C, IsIsometricGerm r Y Z φ ∧ φ.comp g₁ = h₁ ∧ φ.comp g₂ = h₂ := by
  have h := existsUnique_isometricGerm_family (Y' := Bool.rec Y₁ Y₂) (A := Bool.rec A₁ A₂)
    (g := Bool.rec g₁ g₂) (h := Bool.rec h₁ h₂) (Bool.rec hg₁ hg₂) (Bool.rec hp₁ hp₂) hb
    (Bool.rec hh₁ hh₂)
  simpa only [Bool.forall_bool] using h

/-- **The disjoint union of two objects is a coproduct**: maps of the two objects are given by
exactly one map of their union. -/
theorem LineObject.Map.IsUnion.existsUnique {Y₁ Y₂ Y : LineObject S} {Z : LineObject S'}
    {a : Map (.id S) Y₁ Y} {b : Map (.id S) Y₂ Y} (h : a.IsUnion b) (φ : Map r Y₁ Z)
    (ψ : Map r Y₂ Z) : ∃! χ : Map r Y Z, χ.comp a = φ ∧ χ.comp b = ψ := by
  have hp (Y : LineObject S) : IsProperMap fun y : range Y.incl => Y.proj y.1 :=
    LineBordism.core_refl Y ▸ Y.refl.isProperMap_core
  obtain ⟨χ, ⟨hχ, e₁, e₂⟩, hu⟩ := LineFamily.existsUnique_isometricGerm a.isIsometric b.isIsometric
    (hp Y₁) (hp Y₂) h φ.isIsometric ψ.isIsometric
  obtain ⟨χ, rfl⟩ := Map.exists_of_cover (Y := Bool.rec Y₁ Y₂) (Bool.rec a b) (fun y => by
    obtain ⟨x | x, e⟩ := h.2 y
    exacts [⟨false, x, e⟩, ⟨true, x, e⟩]) hχ (b := Bool.rec φ ψ) (Bool.rec e₁ e₂)
  exact ⟨χ, ⟨Map.ext e₁, Map.ext e₂⟩, fun χ' h' => Map.ext (hu _ ⟨χ'.isIsometric,
    congrArg Map.germ h'.1, congrArg Map.germ h'.2⟩)⟩

namespace LineBordism

variable {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {V₀ V₁ : LineObject S'} {B : LineBordism Y₀ Y₁}
  {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {E : LineBordism V₀ V₁}

/-- **The disjoint union of two bordisms is a coproduct**: maps of the two bordisms are given by
exactly one map of their union. -/
theorem Map.IsUnion.existsUnique {b : Map (.id S) B D} {c : Map (.id S) C D} (h : b.IsUnion c)
    (φ : Map r B E) (ψ : Map r C E) : ∃! χ : Map r D E, χ.comp b = φ ∧ χ.comp c = ψ := by
  obtain ⟨χ₀, ⟨e₀, e₀'⟩, -⟩ := h.1.existsUnique φ.onSource ψ.onSource
  obtain ⟨χ₁, ⟨e₁, e₁'⟩, -⟩ := h.2.1.existsUnique φ.onTarget ψ.onTarget
  obtain ⟨χ, ⟨hχ, e, e'⟩, hu⟩ := LineFamily.existsUnique_isometricGerm b.isIsometric c.isIsometric
    B.isProperMap_core C.isProperMap_core h.2.2 φ.isIsometric ψ.isIsometric
  refine ⟨⟨χ, hχ, χ₀, χ₁, ?_, ?_⟩, ⟨Map.ext e e₀ e₁, Map.ext e' e₀' e₁'⟩, fun χ' h' =>
    Map.ext_onFamily (hu _ ⟨χ'.isIsometric, congrArg Map.onFamily h'.1,
      congrArg Map.onFamily h'.2⟩)⟩
  · exact Germ.ext_of_cover b.onSource.isIsometric c.onSource.isIsometric (fun y => by
      obtain ⟨x | x, k⟩ := h.1.2 y
      exacts [.inl ⟨x, k⟩, .inr ⟨x, k⟩])
      (Germ.comp_comp_eq (congrArg LineObject.Map.germ e₀) φ.incoming_comp e b.incoming_comp)
      (Germ.comp_comp_eq (congrArg LineObject.Map.germ e₀') ψ.incoming_comp e' c.incoming_comp)
  · exact Germ.ext_of_cover b.onTarget.isIsometric c.onTarget.isIsometric (fun y => by
      obtain ⟨x | x, k⟩ := h.2.1.2 y
      exacts [.inl ⟨x, k⟩, .inr ⟨x, k⟩])
      (Germ.comp_comp_eq (congrArg LineObject.Map.germ e₁) φ.outgoing_comp e b.outgoing_comp)
      (Germ.comp_comp_eq (congrArg LineObject.Map.germ e₁') ψ.outgoing_comp e' c.outgoing_comp)

end LineBordism

end Supermanifold

end
