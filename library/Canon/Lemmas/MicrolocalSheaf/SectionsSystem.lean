/-
The cohomological system of the sections of a bounded below complex of flasque sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.CohomologicalSystem
import Canon.Lemmas.MicrolocalSheaf.Restriction
import Canon.Topology.Sheaves.Constructible
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cohomology of sections as a cohomological system

For a bounded below complex of flasque sheaves of modules the cohomology groups of the sections
over open sets form a cohomological system, and a map of complexes into a push-forward gives a
comparison of systems.

## Main definitions

* `TopCat.SheafComplex.sectionsSystem`, `TopCat.SheafComplex.sectionsComparison`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) {i : ℤ} {V V' W W' : Opens X}

/-- The cocycles among the sections over `V`. -/
def cocycles (i : ℤ) (V : Opens X) : AddSubgroup (sec F i V) where
  carrier := {c | ∀ j, diff F i j V c = 0}
  zero_mem' := fun j => map_zero _
  add_mem' {a b} ha hb := fun j => by rw [map_add, ha j, hb j, add_zero]
  neg_mem' {a} ha := fun j => by rw [map_neg, ha j, neg_zero]

/-- The coboundaries among the cocycles over `V`. -/
def coboundaries (i : ℤ) (V : Opens X) : AddSubgroup (cocycles F i V) where
  carrier := {c | IsRelCoboundary ⊥ c.1}
  zero_mem' := isRelCoboundary_zero
  add_mem' := IsRelCoboundary.add
  neg_mem' := IsRelCoboundary.neg

/-- The cohomology of the sections over `V` in degree `i`. -/
def Cohomology (i : ℤ) (V : Opens X) : Type u := cocycles F i V ⧸ coboundaries F i V

instance (i : ℤ) (V : Opens X) : AddCommGroup (Cohomology F i V) :=
  inferInstanceAs (AddCommGroup (cocycles F i V ⧸ coboundaries F i V))

/-- The class of a cocycle. -/
def cohomologyClass : cocycles F i V →+ Cohomology F i V := QuotientAddGroup.mk' _

/-- Every class is that of a cocycle. -/
theorem cohomologyClass_surjective :
    Function.Surjective (cohomologyClass F (i := i) (V := V)) :=
  QuotientAddGroup.mk'_surjective _

/-- A class vanishes exactly when its cocycle is a coboundary. -/
theorem cohomologyClass_eq_zero_iff (c : cocycles F i V) :
    cohomologyClass F c = 0 ↔ IsRelCoboundary ⊥ c.1 :=
  QuotientAddGroup.eq_zero_iff c

/-- Two classes agree exactly when their cocycles differ by a coboundary. -/
theorem cohomologyClass_eq_iff (c c' : cocycles F i V) :
    cohomologyClass F c = cohomologyClass F c' ↔ IsRelCoboundary ⊥ (c.1 - c'.1) := by
  rw [← sub_eq_zero, ← map_sub, cohomologyClass_eq_zero_iff]
  rfl

/-- A representing cocycle of a class. -/
def representative (a : Cohomology F i V) : cocycles F i V :=
  (cohomologyClass_surjective F a).choose

/-- The class of a representative. -/
theorem cohomologyClass_representative (a : Cohomology F i V) :
    cohomologyClass F (representative F a) = a :=
  (cohomologyClass_surjective F a).choose_spec

/-- Restriction of cocycles. -/
def cocyclesRes (h : V ≤ W) : cocycles F i W →+ cocycles F i V :=
  AddMonoidHom.codRestrict ((res F (i := i) h).toAddMonoidHom.comp (cocycles F i W).subtype)
    _ fun c j => by
      show diff F i j V (res F h c.1) = 0
      rw [← res_diff, c.2 j, map_zero]

/-- Restriction on cohomology. -/
def cohomologyRes (h : V ≤ W) : Cohomology F i W →+ Cohomology F i V :=
  QuotientAddGroup.map _ _ (cocyclesRes F h) fun _ hc => IsRelCoboundary.res hc h

/-- Restriction of the class of a cocycle. -/
theorem cohomologyRes_class (h : V ≤ W) (c : cocycles F i W) :
    cohomologyRes F h (cohomologyClass F c) = cohomologyClass F (cocyclesRes F h c) :=
  rfl

/-- `z` is an image of `x` under the connecting map: `x` is the difference of sections over `V`
and over `W` whose differentials glue to `z`. -/
def Connects (x : sec F i (V ⊓ W)) (z : sec F (i + 1) (V ⊔ W)) : Prop :=
  ∃ (p : sec F i V) (q : sec F i W), res F inf_le_left p - res F inf_le_right q = x ∧
    res F le_sup_left z = diff F i (i + 1) V p ∧ res F le_sup_right z = diff F i (i + 1) W q

variable {F}

/-- A connecting image is a cocycle. -/
theorem Connects.mem_cocycles {x : sec F i (V ⊓ W)} {z : sec F (i + 1) (V ⊔ W)}
    (h : Connects F x z) : z ∈ cocycles F (i + 1) (V ⊔ W) := by
  obtain ⟨p, q, -, hp, hq⟩ := h
  refine fun j => eq_of_cover₂ le_sup_left le_sup_right le_rfl ?_ ?_
  · rw [res_diff, hp, diff_diff, map_zero]
  · rw [res_diff, hq, diff_diff, map_zero]

/-- Connecting images add. -/
theorem Connects.add {x x' : sec F i (V ⊓ W)} {z z' : sec F (i + 1) (V ⊔ W)}
    (h : Connects F x z) (h' : Connects F x' z') : Connects F (x + x') (z + z') := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  obtain ⟨p', q', rfl, hp', hq'⟩ := h'
  refine ⟨p + p', q + q', ?_, ?_, ?_⟩
  · simp only [map_add]
    abel
  · rw [map_add, map_add, hp, hp']
  · rw [map_add, map_add, hq, hq']

/-- Connecting images restrict. -/
theorem Connects.res {x : sec F i (V ⊓ W)} {z : sec F (i + 1) (V ⊔ W)} (h : Connects F x z)
    (hV : V' ≤ V) (hW : W' ≤ W) :
    Connects F (SheafComplex.res F (inf_le_inf hV hW) x)
      (SheafComplex.res F (sup_le_sup hV hW) z) := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  refine ⟨SheafComplex.res F hV p, SheafComplex.res F hW q, ?_, ?_, ?_⟩
  · simp only [map_sub, res_res]
  · rw [← res_diff, ← hp]
    simp only [res_res]
  · rw [← res_diff, ← hq]
    simp only [res_res]

/-- Injectivity of restriction in terms of classes. -/
theorem resInjective_iff (h : V ≤ W) :
    ResInjective F i h ↔ Function.Injective (cohomologyRes F (i := i) h) := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hr a ha => ?_, fun hr c hc hcb => ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    rw [cohomologyRes_class, cohomologyClass_eq_zero_iff] at ha
    exact (cohomologyClass_eq_zero_iff F c).2 (hr c.1 ⟨c.2, isRel_bot _⟩ ha)
  · exact (cohomologyClass_eq_zero_iff F ⟨c, hc.1⟩).1
      (hr _ ((cohomologyClass_eq_zero_iff F (cocyclesRes F h ⟨c, hc.1⟩)).2 hcb))

/-- Surjectivity of restriction in terms of classes. -/
theorem resSurjective_iff (h : V ≤ W) :
    ResSurjective F i h ↔ Function.Surjective (cohomologyRes F (i := i) h) := by
  refine ⟨fun hr a => ?_, fun hr c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨c', hc', he⟩ := hr c.1 ⟨c.2, isRel_bot _⟩
    exact ⟨cohomologyClass F ⟨c', hc'.1⟩,
      (cohomologyClass_eq_iff F (cocyclesRes F h ⟨c', hc'.1⟩) c).2 he⟩
  · obtain ⟨a, ha⟩ := hr (cohomologyClass F ⟨c, hc.1⟩)
    obtain ⟨c', rfl⟩ := cohomologyClass_surjective F a
    exact ⟨c'.1, ⟨c'.2, isRel_bot _⟩,
      (cohomologyClass_eq_iff F (cocyclesRes F h c') ⟨c, hc.1⟩).1 ha⟩

variable (hfl : ∀ i, (F.X i).IsFlasque)
include hfl

/-- Cocycles on an intersection have connecting images. -/
theorem exists_connects {x : sec F i (V ⊓ W)} (hx : x ∈ cocycles F i (V ⊓ W)) :
    ∃ z, Connects F x z := by
  have := hfl i
  obtain ⟨p, rfl⟩ := res_surjective (F := F) (inf_le_left : V ⊓ W ≤ V) x
  obtain ⟨z, hz₁, hz₂⟩ := exists_glue₂ (diff F i (i + 1) V p) (0 : sec F (i + 1) W) (by
    rw [res_diff, hx, map_zero])
  exact ⟨z, p, 0, by rw [map_zero, sub_zero], hz₁, by rw [hz₂, map_zero]⟩

/-- Connecting images of cohomologous cocycles are cohomologous. -/
theorem isRelCoboundary_sub_of_connects {x x' : sec F i (V ⊓ W)}
    {z z' : sec F (i + 1) (V ⊔ W)} (h : Connects F x z) (h' : Connects F x' z')
    (hx : IsRelCoboundary ⊥ (x - x')) : IsRelCoboundary ⊥ (z - z') := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  obtain ⟨p', q', rfl, hp', hq'⟩ := h'
  obtain ⟨e, -, he⟩ := hx
  have := hfl (i - 1)
  obtain ⟨e', he'⟩ := res_surjective (F := F) (inf_le_left : V ⊓ W ≤ V) e
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue₂ (p - p' - diff F (i - 1) i V e') (q - q') (by
    rw [map_sub, map_sub, map_sub, res_diff, he', he]
    abel)
  have hd : diff F i (i + 1) _ g = z - z' := by
    refine eq_of_cover₂ le_sup_left le_sup_right le_rfl ?_ ?_
    · rw [res_diff, hg₁, map_sub, map_sub, diff_diff, sub_zero, map_sub, hp, hp']
    · rw [res_diff, hg₂, map_sub, map_sub, hq, hq']
  exact hd ▸ (isRel_bot g).isRelCoboundary_diff

/-- The connecting map on classes. -/
def connectingFun (i : ℤ) (V W : Opens X) (a : Cohomology F i (V ⊓ W)) : Cohomology F (i + 1) (V ⊔ W) :=
  cohomologyClass F ⟨(exists_connects hfl (representative F a).2).choose,
    (exists_connects hfl (representative F a).2).choose_spec.mem_cocycles⟩

/-- The connecting map is computed by any connecting image of any representing cocycle. -/
theorem connectingFun_class (c : cocycles F i (V ⊓ W)) {z : sec F (i + 1) (V ⊔ W)}
    (h : Connects F c.1 z) :
    connectingFun hfl i V W (cohomologyClass F c) =
      cohomologyClass F ⟨z, h.mem_cocycles⟩ :=
  (cohomologyClass_eq_iff F _ _).2 (isRelCoboundary_sub_of_connects hfl
    (exists_connects hfl (representative F (cohomologyClass F c)).2).choose_spec h
    ((cohomologyClass_eq_iff F _ _).1 (cohomologyClass_representative F _)))

/-- The connecting homomorphism. -/
def connecting (i : ℤ) (V W : Opens X) : Cohomology F i (V ⊓ W) →+ Cohomology F (i + 1) (V ⊔ W) :=
  AddMonoidHom.mk' (connectingFun hfl i V W) fun a b => by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨c', rfl⟩ := cohomologyClass_surjective F b
    obtain ⟨z, hz⟩ := exists_connects hfl c.2
    obtain ⟨z', hz'⟩ := exists_connects hfl c'.2
    rw [← map_add, connectingFun_class hfl c hz, connectingFun_class hfl c' hz',
      connectingFun_class hfl (c + c') (hz.add hz'), ← map_add]
    rfl

variable (F) in
/-- The cohomological system of the sections of a bounded below complex of flasque sheaves. -/
def sectionsSystem {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (F.X i)) :
    CohomologicalSystem.{u} X where
  H := Cohomology F
  res i _ _ h := cohomologyRes F h
  res_self i V a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    exact congrArg (cohomologyClass F) (Subtype.ext (res_self le_rfl c.1))
  res_res i U V W h h' a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    exact congrArg (cohomologyClass F) (Subtype.ext (res_res h h' c.1))
  δ i V W := connecting hfl i V W
  δ_res i V V' W W' hV hW a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨z, hz⟩ := exists_connects hfl c.2
    exact (congrArg (cohomologyRes F _) (connectingFun_class hfl c hz)).trans
      (connectingFun_class hfl (cocyclesRes F (inf_le_inf hV hW) c) (hz.res hV hW)).symm
  exists_glue i V W a b h := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨c', rfl⟩ := cohomologyClass_surjective F b
    rw [cohomologyRes_class, cohomologyRes_class, cohomologyClass_eq_iff] at h
    obtain ⟨e, -, he⟩ := h
    have := hfl (i - 1)
    obtain ⟨e', he'⟩ := res_surjective (F := F) (inf_le_left : V ⊓ W ≤ V) e
    obtain ⟨t, ht₁, ht₂⟩ := exists_glue₂ (c.1 - diff F (i - 1) i V e') c'.1 (by
      rw [map_sub, res_diff, he', he]
      exact sub_sub_cancel _ _)
    have htc : t ∈ cocycles F i (V ⊔ W) := fun j => by
      refine eq_of_cover₂ le_sup_left le_sup_right le_rfl ?_ ?_
      · rw [res_diff, ht₁, map_sub, c.2 j, diff_diff, sub_zero, map_zero]
      · rw [res_diff, ht₂, c'.2 j, map_zero]
    refine ⟨cohomologyClass F ⟨t, htc⟩, ?_, ?_⟩
    · rw [cohomologyRes_class, cohomologyClass_eq_iff]
      show IsRelCoboundary ⊥ (res F le_sup_left t - c.1)
      rw [ht₁, sub_sub_cancel_left, ← map_neg]
      exact (isRel_bot (-e')).isRelCoboundary_diff
    · exact congrArg (cohomologyClass F) (Subtype.ext ht₂)
  exists_δ_eq i V W a h₁ h₂ := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    rw [cohomologyRes_class, cohomologyClass_eq_zero_iff] at h₁ h₂
    obtain ⟨p, -, hp⟩ := h₁.exists_diff (i := i) rfl
    obtain ⟨q, -, hq⟩ := h₂.exists_diff (i := i) rfl
    have hz : Connects F (res F inf_le_left p - res F inf_le_right q) c.1 :=
      ⟨p, q, rfl, hp.symm, hq.symm⟩
    have hx : (res F inf_le_left p - res F inf_le_right q : sec F i (V ⊓ W)) ∈
        cocycles F i (V ⊓ W) := fun j => by
      by_cases hj : i + 1 = j
      · subst hj
        rw [map_sub, ← res_diff, ← res_diff, hp, hq]
        show res F inf_le_left (res F le_sup_left c.1) -
          res F inf_le_right (res F le_sup_right c.1) = 0
        simp only [res_res, sub_self]
      · exact diff_of_ne hj _
    exact ⟨_, connectingFun_class hfl ⟨_, hx⟩ hz⟩
  δ_eq_zero_iff i V W a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    constructor
    · intro h
      obtain ⟨z, hz⟩ := exists_connects hfl c.2
      have hz0 := (cohomologyClass_eq_zero_iff F _).1 ((connectingFun_class hfl c hz).symm.trans h)
      obtain ⟨g, -, hg⟩ := hz0.exists_diff (i := i) rfl
      obtain ⟨p, q, hpq, hp, hq⟩ := hz
      change diff F i (i + 1) _ g = z at hg
      have hpc : p - res F le_sup_left g ∈ cocycles F i V := fun j => by
        by_cases hj : i + 1 = j
        · subst hj
          rw [map_sub, ← res_diff, hg, hp, sub_self]
        · exact diff_of_ne hj _
      have hqc : q - res F le_sup_right g ∈ cocycles F i W := fun j => by
        by_cases hj : i + 1 = j
        · subst hj
          rw [map_sub, ← res_diff, hg, hq, sub_self]
        · exact diff_of_ne hj _
      refine ⟨cohomologyClass F ⟨_, hpc⟩, cohomologyClass F ⟨_, hqc⟩, ?_⟩
      rw [cohomologyRes_class, cohomologyRes_class, ← map_sub]
      refine congrArg (cohomologyClass F) (Subtype.ext ?_)
      show res F inf_le_left (p - res F le_sup_left g) -
        res F inf_le_right (q - res F le_sup_right g) = c.1
      rw [map_sub, map_sub, res_res, res_res, sub_sub_sub_cancel_right, hpq]
    · rintro ⟨b, b', h⟩
      obtain ⟨p, rfl⟩ := cohomologyClass_surjective F b
      obtain ⟨q, rfl⟩ := cohomologyClass_surjective F b'
      rw [← h]
      have hz : Connects F (cocyclesRes F inf_le_left p - cocyclesRes F inf_le_right q :
          cocycles F i (V ⊓ W)).1 0 :=
        ⟨p.1, q.1, rfl, by rw [map_zero, p.2], by rw [map_zero, q.2]⟩
      refine Eq.trans (congrArg _ ?_) ((connectingFun_class hfl _ hz).trans (map_zero _))
      rw [map_sub, cohomologyRes_class, cohomologyRes_class]
  eq_zero_bot i a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    rw [cohomologyClass_eq_zero_iff, show c.1 = 0 from
      eq_of_cover (Vs := fun a : Empty => (a.elim : Opens X)) (fun a => a.elim) bot_le
        fun a => a.elim]
    exact isRelCoboundary_zero
  bottom := n₀
  eq_zero_below i hi V a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    rw [cohomologyClass_eq_zero_iff, eq_zero_of_isZero (hb i hi) c.1]
    exact isRelCoboundary_zero

section Comparison

omit hfl

variable {X' : TopCat.{u}} {g : X' ⟶ X}
  {G : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X') ℤ}
  (u : F ⟶ ((Sheaf.pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj G)

/-- The map on sections of a map of complexes into a push-forward. -/
def sectionsMap (i : ℤ) (V : Opens X) :
    sec F i V →ₗ[R] sec G i (Opens.comap g.hom V) :=
  ((u.f i).hom.app (op V)).hom

/-- The map on sections commutes with restriction. -/
theorem sectionsMap_res (h : V ≤ W) (s : sec F i W) :
    sectionsMap u i V (res F h s) =
      res G (OrderHomClass.mono (Opens.comap g.hom) h) (sectionsMap u i W s) :=
  ConcreteCategory.congr_hom ((u.f i).hom.naturality (homOfLE h).op) s

/-- The map on sections commutes with the differentials. -/
theorem sectionsMap_diff (j : ℤ) (s : sec F i V) :
    sectionsMap u j V (diff F i j V s) = diff G i j _ (sectionsMap u i V s) :=
  (ConcreteCategory.congr_hom
    (congrArg (fun ψ => (ψ : F.X i ⟶ _).hom.app (op V)) (u.comm i j)) s).symm

/-- The map on cocycles. -/
def cocyclesMap (i : ℤ) (V : Opens X) :
    cocycles F i V →+ cocycles G i (Opens.comap g.hom V) :=
  AddMonoidHom.codRestrict ((sectionsMap u i V).toAddMonoidHom.comp (cocycles F i V).subtype)
    _ fun c j => by
      show diff G i j _ (sectionsMap u i V c.1) = 0
      rw [← sectionsMap_diff, c.2 j, map_zero]

/-- The map on cohomology of sections. -/
def cohomologyMap (i : ℤ) (V : Opens X) :
    Cohomology F i V →+ Cohomology G i (Opens.comap g.hom V) :=
  QuotientAddGroup.map _ _ (cocyclesMap u i V) fun c hc => by
    obtain ⟨b, -, hb⟩ := hc
    exact ⟨sectionsMap u (i - 1) V b, isRel_bot _,
      (sectionsMap_diff u i b).symm.trans (congrArg _ hb)⟩

/-- A connecting image maps to a connecting image. -/
theorem Connects.map {x : sec F i (V ⊓ W)} {z : sec F (i + 1) (V ⊔ W)} (h : Connects F x z) :
    Connects G
      (SheafComplex.res G (le_of_eq (map_inf (Opens.comap g.hom) V W).symm) (sectionsMap u i _ x))
      (SheafComplex.res G (le_of_eq (map_sup (Opens.comap g.hom) V W).symm)
        (sectionsMap u (i + 1) _ z)) := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  refine ⟨sectionsMap u i V p, sectionsMap u i W q, ?_, ?_, ?_⟩
  · simp only [map_sub, sectionsMap_res, res_res]
  · rw [← sectionsMap_diff, ← hp, sectionsMap_res, res_res]
  · rw [← sectionsMap_diff, ← hq, sectionsMap_res, res_res]

/-- A map of complexes into a push-forward gives a comparison of the systems of sections. -/
def sectionsComparison (hflF : ∀ i, (F.X i).IsFlasque) {n₀ : ℤ}
    (hbF : ∀ i < n₀, IsZero (F.X i)) (hflG : ∀ i, (G.X i).IsFlasque) {m₀ : ℤ}
    (hbG : ∀ i < m₀, IsZero (G.X i)) :
    CohomologicalSystem.Comparison (sectionsSystem F hflF hbF) (sectionsSystem G hflG hbG)
      g.hom where
  app := cohomologyMap u
  app_res i V W h a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    exact congrArg (cohomologyClass G) (Subtype.ext (sectionsMap_res u h c.1))
  app_δ i V W a := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨z, hz⟩ := exists_connects hflF c.2
    refine Eq.trans ?_ (connectingFun_class hflG
      (cocyclesRes G (le_of_eq (map_inf (Opens.comap g.hom) V W).symm) (cocyclesMap u i _ c))
      (hz.map u)).symm
    exact congrArg (fun t => cohomologyRes G _ (cohomologyMap u (i + 1) (V ⊔ W) t))
      (connectingFun_class hflF c hz)

end Comparison

end TopCat.SheafComplex
