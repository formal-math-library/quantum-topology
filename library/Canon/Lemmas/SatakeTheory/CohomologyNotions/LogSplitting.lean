import Canon.ClassicalLanglands.ChernClass.LogExtension
import Canon.Lemmas.ClassicalLanglands.ChernClass.DoubledDiscBundle
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ExtensionCriterion
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Extensions that split over the frames of a line bundle

Let `N ⊂ D_X` be the operators that kill `1`, and `L` a line bundle. An extension of `N` by `O_X`
may split over the frames of `L` so that for a change of frame `g` two splittings differ by
`P ↦ P (log g)`. The logarithmic extension of `L` does. If the product of such an extension with
`0 → N → D_X → O_X → 0` is zero, then `P (log g)` is regular on either side up to a value of `P`; on
the disc with doubled origin `1/t` has a residue, so there the product is not zero.

## Main definitions

* `ClassicalLanglands.IsLogSplitting`: the splittings.
* `ClassicalLanglands.frameSection`: those of the logarithmic extension, with value zero at the
  frame.

## Main results

* `ClassicalLanglands.IsLogSplitting.exists_of_extClass_comp_eq_zero`: the criterion.
* `ClassicalLanglands.IsLogSplitting.extClass_comp_ne_zero`: the disc with doubled origin.
* `ClassicalLanglands.isLogSplitting_frameSection`: the logarithmic extension.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry LanglandsStatement

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

variable [CharZero k] {L : X.left.Modules} {E : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Splittings over the frames of `L` of a map `p` onto the operators that kill `1`, which for a
change of frame `g` differ by the image under `i` of `P ↦ P (log g)`. -/
structure IsLogSplitting (i : structureModule X ⟶ E) (p : E ⟶ augmentationIdeal X)
    (s : ∀ c : Frame L ⊤, (augmentationIdeal X).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)) : Prop where
  /-- They split `p`. -/
  app_apply : ∀ (c : Frame L ⊤) (P : augmentationSections X c.support.1),
    p.val.app (op c.support.1) (s c P) = P
  /-- The change of frame. -/
  restrict_apply : ∀ (c d : Frame L ⊤) (h : d.support.1 ≤ c.support.1)
    (g : Γ(X.left, d.support.1)ˣ),
    d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec →
      ∀ P : augmentationSections X c.support.1, restrictSection E h (s c P) =
        s d (restrictSection (augmentationIdeal X) h P) +
          i.val.app (op d.support.1) (logDerivative g (operatorAt P.1 d.support h))

variable {i : structureModule X ⟶ E} {p : E ⟶ augmentationIdeal X}
  {s : ∀ c : Frame L ⊤, (augmentationIdeal X).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)}

/-- The splitting at a restricted frame is the restriction. -/
theorem IsLogSplitting.restrict_apply_restrict (hs : IsLogSplitting i p s) (c : Frame L ⊤)
    (W : X.left.affineOpens) (h : W.1 ≤ c.support.1) (P : augmentationSections X c.support.1) :
    restrictSection E h (s c P) =
      s (c.restrict W h le_top) (restrictSection (augmentationIdeal X) h P) := by
  refine (hs.restrict_apply c (c.restrict W h le_top) h 1 (one_smul _ _).symm P).trans ?_
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  exact (congrArg (i.val.app (op W.1))
    (logDerivative_one_eq_zero (A := Γ(X.left, W.1)) (operatorAt P.1 W h))).trans (map_zero _)

variable {f : augmentationIdeal X ⟶ SheafOfModules.unit (differentialOperatorSheaf X)}
  {e : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ structureModule X} {w : f ≫ e = 0}
  {w' : i ≫ p = 0}

attribute [local instance] SheafOfModules.hasExt

/-- If the product of the two extensions is zero, then on the overlap of two frames, each on an open
that is the smallest neighbourhood of a point, `P (log g)` is a difference of regular functions plus
a value of `P`. -/
theorem IsLogSplitting.exists_of_extClass_comp_eq_zero (hs : IsLogSplitting i p s)
    (hA : (ShortComplex.mk f e w).ShortExact)
    (hf : ∀ (U : X.left.Opens) (P : augmentationSections X U), f.val.app (op U) P = P.1)
    (hS : (ShortComplex.mk i p w').ShortExact) (h0 : hA.extClass.comp hS.extClass rfl = 0)
    (c d : Frame L ⊤) (x y : X.left) (hx : x ∈ c.support.1)
    (hy : y ∈ d.support.1) (hcmin : ∀ V : X.left.Opens, x ∈ V → c.support.1 ≤ V)
    (hdmin : ∀ V : X.left.Opens, y ∈ V → d.support.1 ≤ V) (W : X.left.affineOpens)
    (hWc : W.1 ≤ c.support.1) (hWd : W.1 ≤ d.support.1) (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE hWd).op d.vec =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE hWc).op c.vec)
    (P : augmentationSections X ⊤) :
    ∃ (a : Γ(X.left, c.support.1)) (b : Γ(X.left, d.support.1)) (h : Γ(X.left, W.1)),
      logDerivative g (operatorAt P.1 W le_top) =
        restrictSections X hWc a - restrictSections X hWd b + P.1.1 ⟨W.1, le_top⟩ h := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨I, Q, ι, π, v, hI, φ, q, hi, hφ⟩ := Abelian.exists_of_extClass_comp_eq_zero hA hS h0
  have : Epi π := hI.epi_g
  let PV : ∀ V : X.left.Opens, augmentationSections X V := fun V =>
    restrictSection (augmentationIdeal X) (le_top : V ≤ ⊤) P
  let cW : Frame L ⊤ := c.restrict W hWc le_top
  let dW : Frame L ⊤ := d.restrict W hWd le_top
  let zc : E.val.obj (op W.1) := s cW (PV W.1)
  let zd : E.val.obj (op W.1) := s dW (PV W.1)
  let t : (structureModule X).val.obj (op W.1) := logDerivative g (operatorAt P.1 W le_top)
  have h₁ : restrictSection E hWc (s c (PV c.support.1)) = zc :=
    hs.restrict_apply_restrict c W hWc _
  have h₂ : restrictSection E hWd (s d (PV d.support.1)) = zd :=
    hs.restrict_apply_restrict d W hWd _
  have h₃ : zc = zd + i.val.app (op W.1) t :=
    (restrictSection_self E _).symm.trans (hs.restrict_apply cW dW le_rfl g
      (hg.trans (congrArg _ (map_map_sections hWc le_rfl c.vec).symm)) (PV W.1))
  have h₄ : ∀ c' : Frame L ⊤, (p ≫ f).val.app (op c'.support.1) (s c' (PV c'.support.1)) =
      (PV c'.support.1).1 := fun c' =>
    (congrArg (f.val.app (op c'.support.1)) (hs.app_apply c' _)).trans (hf _ _)
  obtain ⟨a, b, h, hab⟩ := exists_eq_sub_add_smul (ψ := p ≫ f) (r := (PV W.1).1) hI
    (hφ.trans (Category.assoc _ _ _).symm) hi hWc hWd (surjective_app_of_minimal π hx hcmin)
    (surjective_app_of_minimal π hy hdmin) (s c (PV c.support.1)) (s d (PV d.support.1)) t
    (h₁.trans (h₃.trans (congrArg (· + _) h₂.symm)))
    ((congrArg _ h₁).trans (h₄ cW)) ((congrArg _ h₂).trans (h₄ dW))
  exact ⟨a, b, h, hab⟩

section Frames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L : X.left.Modules}

/-- A frame takes each frame on a smaller open to a unit. -/
theorem Frame.exists_smul_eq {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) (c : Frame L V) :
    ∃ g : Γ(X.left, c.support.1)ˣ,
      c.vec = (g : Γ(X.left, c.support.1)) • L.presheaf.map (homOfLE c.le).op v := by
  obtain ⟨a, ha⟩ := (hv c.support.1 c.le).2 c.vec
  obtain ⟨b, hb⟩ := (c.isFrame c.support.1 le_rfl).2 (L.presheaf.map (homOfLE c.le).op v)
  have hid : L.presheaf.map (homOfLE (le_refl c.support.1)).op c.vec = c.vec := by
    rw [show (homOfLE (le_refl c.support.1)).op = 𝟙 _ from rfl, L.presheaf.map_id]
    rfl
  replace ha : a • L.presheaf.map (homOfLE c.le).op v = c.vec := ha
  replace hb : b • c.vec = L.presheaf.map (homOfLE c.le).op v :=
    (congrArg (b • ·) hid).symm.trans hb
  have h1 : b * a = 1 := (hv c.support.1 c.le).1 (show (b * a) • _ = (1 : Γ(X.left, _)) • _ by
    rw [mul_smul, ha, hb, one_smul])
  exact ⟨⟨a, b, by rw [mul_comm, h1], h1⟩, ha.symm⟩

/-- The unit that takes a frame to another. -/
def Frame.unit {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) (c : Frame L V) :
    Γ(X.left, c.support.1)ˣ :=
  (c.exists_smul_eq hv).choose

theorem Frame.unit_smul {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) (c : Frame L V) :
    c.vec = (c.unit hv : Γ(X.left, c.support.1)) • L.presheaf.map (homOfLE c.le).op v :=
  (c.exists_smul_eq hv).choose_spec

theorem Frame.eq_unit {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) (c : Frame L V)
    {g : Γ(X.left, c.support.1)ˣ}
    (hg : c.vec = (g : Γ(X.left, c.support.1)) • L.presheaf.map (homOfLE c.le).op v) :
    g = c.unit hv :=
  Units.ext ((hv c.support.1 c.le).1 (hg.symm.trans (c.unit_smul hv)))

/-- A change of frame multiplies the unit. -/
theorem Frame.unit_eq_mul {V : X.left.Opens} {v : Γ(L, V)} (hv : IsFrame L v) (c d : Frame L V)
    (h : d.support.1 ≤ c.support.1) (g : Γ(X.left, d.support.1)ˣ)
    (hg : d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec) :
    d.unit hv = g * Units.map (restrictSections X h : Γ(X.left, c.support.1) →* _) (c.unit hv) := by
  refine (d.eq_unit hv ?_).symm
  rw [hg, c.unit_smul hv, Scheme.Modules.map_smul, map_map_sections c.le h, Units.val_mul, mul_smul]
  rfl

variable [CharZero k]

set_option maxHeartbeats 1000000 in
/-- The section of the logarithmic extension with value zero at a given frame. -/
def frameSection (c : Frame L ⊤) : (augmentationIdeal X).val.obj (op c.support.1) ⟶
    (logExtension X L).val.obj (op c.support.1) :=
  ModuleCat.ofHom (X := (augmentationPresheaf X).obj (op c.support.1))
    (Y := (logExtensionPresheaf X L).obj (op c.support.1))
    { toFun := fun P => ⟨(fun d => logDerivative (d.unit c.isFrame)
        (operatorAt P.1 d.support d.le), P.1), P.2, fun d d' h g hg => by
        show logDerivative (d'.unit c.isFrame) _ =
          restrictSections X h (logDerivative (d.unit c.isFrame) _) + _
        rw [Frame.unit_eq_mul c.isFrame d d' h g hg, logDerivative_mul, add_comm,
          map_logDerivative (restrictSections X h) (d.unit c.isFrame)
            (operatorAt P.1 d.support d.le) (operatorAt P.1 d'.support d'.le)
            fun s => P.1.2.1 ⟨d.support.1, d.le⟩ ⟨d'.support.1, d'.le⟩ h s]⟩
      map_add' := fun P Q => Subtype.ext (Prod.ext (funext fun d =>
        map_add (logDerivative (d.unit c.isFrame)) (operatorAt P.1 d.support d.le)
          (operatorAt Q.1 d.support d.le)) rfl)
      map_smul' := fun Q P => Subtype.ext (Prod.ext (funext fun d =>
        logDerivative_mul_of_apply_one_eq_zero (d.unit c.isFrame) (operatorAt Q d.support d.le)
          (operatorAt P.1 d.support d.le) (P.2 ⟨d.support.1, d.le⟩)) rfl) }

/-- The logarithmic extension splits over the frames. -/
theorem isLogSplitting_frameSection {i : structureModule X ⟶ logExtension X L}
    {p : logExtension X L ⟶ augmentationIdeal X}
    (hi : ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
      (i.val.app (op U) a : logExtensionSections X L U).1 =
        (fun c => restrictSections X c.le a, 0))
    (hp : ∀ (U : X.left.Opens) (z : logExtensionSections X L U),
      (p.val.app (op U) z : augmentationSections X U).1 = z.1.2) :
    IsLogSplitting i p (frameSection (L := L)) where
  app_apply c P := Subtype.ext (hp c.support.1 (frameSection c P))
  restrict_apply c d h g hg P := by
    let t : Γ(X.left, d.support.1) := logDerivative g (operatorAt P.1 d.support h)
    have ht := hi d.support.1 t
    refine Subtype.ext (Prod.ext (funext fun c' => ?_) ?_)
    · let u : Γ(X.left, c'.support.1)ˣ := (c'.widen h).unit c.isFrame
      let r : Γ(X.left, d.support.1) →ₐ[k] Γ(X.left, c'.support.1) := restrictSections X c'.le
      have hu : u = c'.unit d.isFrame * Units.map (r : Γ(X.left, d.support.1) →* _) g := by
        refine ((c'.widen h).eq_unit c.isFrame ?_).symm
        refine (c'.unit_smul d.isFrame).trans ((congrArg (fun v =>
          (c'.unit d.isFrame : Γ(X.left, c'.support.1)) • L.presheaf.map (homOfLE c'.le).op v)
            hg).trans ?_)
        rw [Scheme.Modules.map_smul, map_map_sections h c'.le, ← mul_smul]
        rfl
      have key : logDerivative u (operatorAt P.1 c'.support (c'.le.trans h)) =
          logDerivative (c'.unit d.isFrame) (operatorAt P.1 c'.support (c'.le.trans h)) + r t := by
        rw [hu, logDerivative_mul]
        exact congrArg _ (map_logDerivative r g (operatorAt P.1 d.support h)
          (operatorAt P.1 c'.support (c'.le.trans h))
          fun s => P.1.2.1 ⟨d.support.1, h⟩ ⟨c'.support.1, c'.le.trans h⟩ c'.le s).symm
      exact key.trans (congrArg (logDerivative (c'.unit d.isFrame)
        (operatorAt P.1 c'.support (c'.le.trans h)) + ·)
          (congrArg (fun z : (∀ c : Frame L d.support.1, FrameValue c) × _ => (z.1 c').fn) ht)).symm
    · exact ((congrArg (_ + ·) (congrArg Prod.snd ht)).trans (add_zero _)).symm

end Frames

section DoubledDisc

open DoubledDisc

variable (k : Type u) [Field k] [CharZero k]

private theorem mul_logDerivative_derivation {A : Type*} [CommRing A] [Algebra k A] (g : Aˣ)
    (v : Derivation k A A) : (g : A) * logDerivative g
      (⟨v.toLinearMap, 1, Derivation.isDifferentialOperatorLE_one v⟩ :
        differentialOperators k A) = v g := by
  rw [logDerivative_apply, Module.End.logOneAdd_eq_sum (n := 2)
    (conjugationDefect_pow_eq_zero g (Derivation.isDifferentialOperatorLE_one v))]
  simp [Finset.sum_range_succ, conjugationDefect_apply, pow_succ, mul_add, ← mul_assoc]

variable {k} in
/-- On the disc with doubled origin the product of the two extensions is not zero for the line
bundle with transition function `t`: `1/t` has a residue. -/
theorem IsLogSplitting.extClass_comp_ne_zero
    {E : SheafOfModules.{u} (differentialOperatorSheaf (space k))}
    {i : structureModule (space k) ⟶ E} {p : E ⟶ augmentationIdeal (space k)}
    {s : ∀ c : Frame (vanishing k) ⊤, (augmentationIdeal (space k)).val.obj (op c.support.1) ⟶
      E.val.obj (op c.support.1)} (hs : IsLogSplitting i p s)
    {f : augmentationIdeal (space k) ⟶ SheafOfModules.unit (differentialOperatorSheaf (space k))}
    {e : SheafOfModules.unit (differentialOperatorSheaf (space k)) ⟶ structureModule (space k)}
    {w : f ≫ e = 0} {w' : i ≫ p = 0} (hA : (ShortComplex.mk f e w).ShortExact)
    (hf : ∀ (U : (space k).left.Opens) (P : augmentationSections (space k) U),
      f.val.app (op U) P = P.1)
    (hS : (ShortComplex.mk i p w').ShortExact) : hA.extClass.comp hS.extClass rfl ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := isUnit_coordinate k
  obtain ⟨a, b, z, h⟩ := hs.exists_of_extClass_comp_eq_zero hA hf hS h0
    (Frame.mk (chartOpen k false) le_top (oneSection k) (isFrame_oneSection k))
    (Frame.mk (chartOpen k true) le_top (coordinateSection k) (isFrame_coordinateSection k))
    (origin k false) (origin k true) (origin_mem k false) (origin_mem k true)
    (fun _ h => chartOpen_le k h) (fun _ h => chartOpen_le k h) (overlap k)
    (overlap_le k false) (overlap_le k true) g
    (Subtype.ext (by
      show restrictSections (space k) (overlap_le k true) (coordinate k) =
        (g : Γ((space k).left, (overlap k).1)) * restrictSections (space k) (overlap_le k false) 1
      rw [map_one, mul_one, hg]))
    ⟨ddt k, ddt_mem k⟩
  have h' : (g : Γ((space k).left, (overlap k).1)) *
      logDerivative g (operatorAt (ddt k) (overlap k) le_top) = ddtOn (overlap k).1 g :=
    mul_logDerivative_derivation k g (ddtOn (overlap k).1)
  rw [h] at h'
  have e' := congrArg (expansion k (overlap k).1 le_rfl) h'
  rw [map_mul, map_add, map_sub] at e'
  have h1 : expansion k (overlap k).1 le_rfl (g : Γ((space k).left, (overlap k).1)) =
      algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X := by
    rw [hg, expansion_restrict, expansion_chartOpen, chartFun_coordinate]
  have h2 : expansion k (overlap k).1 le_rfl
      (ddtOn (overlap k).1 (g : Γ((space k).left, (overlap k).1))) = 1 := by
    refine (expansion_ddtSection le_rfl _).trans ?_
    rw [h1, deriv_algebraMap, PowerSeries.derivative_X, map_one]
  have h3 : expansion k (overlap k).1 le_rfl ((ddt k).1 ⟨(overlap k).1, le_top⟩ z) =
      deriv k (expansion k (overlap k).1 le_rfl z) := expansion_ddtSection le_rfl z
  rw [h1, h2, h3] at e'
  refine residue_false k (chartFun k false a) (chartFun k true b)
    (expansion k (overlap k).1 le_rfl z) (e'.symm.trans ?_)
  congr 3
  · exact (expansion_restrict le_rfl (overlap_le k false) a).trans (expansion_chartOpen k false a)
  · exact (expansion_restrict le_rfl (overlap_le k true) b).trans (expansion_chartOpen k true b)

end DoubledDisc

end ClassicalLanglands

end
