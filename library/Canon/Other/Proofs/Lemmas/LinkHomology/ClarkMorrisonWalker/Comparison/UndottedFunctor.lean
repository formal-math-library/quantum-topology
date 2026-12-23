import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainFunctor

/-!
# Undotted cobordisms among disoriented ones

A cobordism without dots between families of circles is a disoriented surface without seams and
without dots. S, T and 4Tu follow from the relations of undotted disoriented surfaces, so this is
a linear functor from Bar-Natan's category to that of Clark, Morrison and Walker. It keeps Euler
characteristics.

## Main definitions

* `ClarkMorrisonWalker.plainFunctor`.

## Main results

* `ClarkMorrisonWalker.plainFunctor_map_ofCobordism`;
* `ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData LinkHomology Sum DisorientedSurface LocalPictures

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

/-- A cobordism between smoothings without ends as one between their circles. -/
def circlesCobordism {X Y : Smoothing 0} (f : Cobordism X Y) :
    Cobordism (Smoothing.ofCircles X.Circle) (Smoothing.ofCircles Y.Circle) where
  components := f.components
  countP_eq_one := f.countP_eq_one
  isSurface p hp := by
    obtain ⟨g, hg⟩ := (isSurface_zero_iff _).1 (f.isSurface p hp)
    exact (isSurface_zero_iff _).2 ⟨g, hg⟩

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- The pictures of S, T and 4Tu are the surfaces of those of Bar-Natan. -/
theorem localPictures_plainSurface :
    (closedRegion 1).IsHomeomorphic (plainSurface (Cobordism.closedSurface 1 0)) ∧
    ∀ (i j : Fin 4) (h : i ≠ j),
      (tube i j).IsHomeomorphic (plainSurface (Cobordism.tube i j h)) := by
  refine ⟨isHomeomorphic_of_flat rfl, fun i j h => ?_⟩
  refine isHomeomorphic_of_flat ?_
  rw [DottedDescent.flat_tube, flat_plainSurface (S := DisorientedSmoothing.ofCircles (Fin 4))
    (T := DisorientedSmoothing.empty)]
  revert i j
  decide +kernel

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- Equal cobordisms have homeomorphic surfaces. -/
theorem isHomeomorphic_plainSurface_of_eq
    {f g : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)} (h : f = g) :
    (plainSurface f).IsHomeomorphic (plainSurface g) :=
  h ▸ isHomeomorphic_refl _

/-- A surface of the circles is undotted if the cobordism is. -/
theorem isUndotted_plainSurface
    {f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)}
    (hf : f.IsUndotted) : (plainSurface f).IsUndotted := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact hf q hq

/-- The Euler characteristic of the surface of an undotted cobordism is its degree. -/
theorem eulerChar_plainSurface
    {f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)}
    (hf : f.IsUndotted) : (plainSurface f).eulerChar = f.degree := by
  have h : (f.components.map fun p => p.dots).sum = 0 := Multiset.sum_eq_zero fun d hd => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
    exact hf p hp
  have hsum : ((plainSurface f).regions.map ComponentData.degree).sum =
      4 * (f.components.map ComponentData.degree).sum := by
    simp only [plainSurface, Multiset.map_map]
    exact Multiset.sum_map_mul_left (s := f.components) (a := (4 : ℤ))
  rw [DisorientedSurface.eulerChar, hsum, Cobordism.degree]
  simp only [h, Nat.cast_zero, mul_zero, sub_zero]
  omega

/-- The combinations that S, T and 4Tu kill go to zero. -/
theorem plainLinear_eq_zero_of_localRelations
    {z : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle) →₀ R}
    (hz : z ∈ localSubmodule (localRelations R) _ _) :
    plainLinear (dottedNeckRelations R ω) z = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [_root_.map_add, ha, hb, add_zero]
  | smul c _ _ ha => rw [map_smul, ha, smul_zero]
  | mem z hz =>
    obtain ⟨r, hr, X, rfl⟩ := hz
    obtain ⟨hs, -, -, -, -⟩ := relationPictures_plainSurface
    obtain ⟨hT, htube⟩ := localPictures_plainSurface
    let L := plainLinear (dottedNeckRelations R ω) (S := S) (T := T)
    have hmap : ∀ (P : Cobordism (Smoothing.ofCircles (Fin r.1)) Smoothing.empty) (c : R),
        L (glueLocal X (Finsupp.single P c)) =
          c • DisorientedLocalCob.ofSurface (plainSurface (X.comp
            (Cobordism.sideBySide (Cobordism.id (Smoothing.ofCircles T.Circle)) P))) :=
      fun P c => by simp [L, plainLinear, glueLocal, Finsupp.mapDomain_single]
    have hsub : ∀ a b, L (glueLocal X (a - b)) = L (glueLocal X a) - L (glueLocal X b) :=
      fun a b => by rw [glueLocal, Finsupp.mapDomain_sub, map_sub]; rfl
    have hadd : ∀ a b, L (glueLocal X (a + b)) = L (glueLocal X a) + L (glueLocal X b) :=
      fun a b => by rw [glueLocal, Finsupp.mapDomain_add, _root_.map_add]; rfl
    have hzero : ∀ {q : DisorientedPicture R}, q ∈ disorientedRelations R ω →
        (DisorientedLocalCob.ofCombination (glueRelation T q) :
          (DisorientedLocalCob.of _ : DisorientedLocalCob (dottedNeckRelations R ω)) ⟶
            DisorientedLocalCob.of T) = 0 := fun {q} hq =>
      (CategoryTheory.Quotient.functor_map_eq_iff _ (glueRelation T q)
        (0 : Free.of R (DisorientedSmoothing.disjointUnion T q.1) ⟶ Free.of R T)).2 (by
        simpa [relationHom] using DottedDescent.glueRelation_mem_dotted hq T)
    simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    show L _ = 0
    rcases hr with rfl | rfl | rfl
    · rw [hmap, one_smul, ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X
        (Equiv.refl _) _ (P' := Cobordism.closedSurface 0 0) rfl hs,
        ofSurface_insertPicture_eq_zero T (by simp [dottedNeckRelations]), Limits.comp_zero]
    · have key := hzero (q := ⟨DisorientedSmoothing.empty, Finsupp.single (closedRegion 1) 1 -
        Finsupp.single (DisorientedSurface.refl _) 2⟩) (by simp [disorientedRelations])
      let C : (DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R) →
          ((DisorientedLocalCob.of (DisorientedSmoothing.disjointUnion T
              DisorientedSmoothing.empty) :
            DisorientedLocalCob (dottedNeckRelations R ω)) ⟶ DisorientedLocalCob.of T) :=
        fun q => DisorientedLocalCob.ofCombination
          (glueRelation T ⟨DisorientedSmoothing.empty, q⟩)
      have hCsub : ∀ a b, C (a - b) = C a - C b := fun a b =>
        ofCombination_glueRelation_sub T a b
      have hC : ∀ (Q : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
          (c : R), C (Finsupp.single Q c) =
            c • DisorientedLocalCob.ofSurface (insertPicture T Q) := fun Q c =>
        ofCombination_glueRelation_single T Q c
      change C _ = 0 at key
      rw [hCsub, hC, hC, one_smul] at key
      rw [hsub, hmap, hmap, one_smul,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X (Equiv.refl _) _
          (P' := Cobordism.closedSurface 1 0) rfl hT,
        ofSurface_plainSurface_glue (M := DisorientedSmoothing.empty) X (Equiv.refl _) _
          (P' := Cobordism.id Smoothing.empty) rfl
          (isHomeomorphic_plainSurface_id DisorientedSmoothing.empty).symm,
        ← Linear.comp_smul, ← Preadditive.comp_sub, key, Limits.comp_zero]
    · have key := hzero (q := ⟨DisorientedSmoothing.ofCircles (Fin 4),
        Finsupp.single (tube 0 1) 1 + Finsupp.single (tube 2 3) 1 -
          Finsupp.single (tube 0 2) 1 - Finsupp.single (tube 1 3) 1⟩)
        (by simp [disorientedRelations])
      let C : (DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 4))
          DisorientedSmoothing.empty →₀ R) →
          ((DisorientedLocalCob.of (DisorientedSmoothing.disjointUnion T
              (DisorientedSmoothing.ofCircles (Fin 4))) :
            DisorientedLocalCob (dottedNeckRelations R ω)) ⟶ DisorientedLocalCob.of T) :=
        fun q => DisorientedLocalCob.ofCombination
          (glueRelation T ⟨DisorientedSmoothing.ofCircles (Fin 4), q⟩)
      have hCsub : ∀ a b, C (a - b) = C a - C b := fun a b =>
        ofCombination_glueRelation_sub T a b
      have hCadd : ∀ a b, C (a + b) = C a + C b := fun a b =>
        (congrArg DisorientedLocalCob.ofCombination
          (DottedDescent.glueRelation_add T a b)).trans (ofCombination_add _ _)
      have hC : ∀ i j, C (Finsupp.single (tube i j) 1) =
          DisorientedLocalCob.ofSurface (insertPicture T (tube i j)) := fun i j =>
        (ofCombination_glueRelation_single T (tube i j) (1 : R)).trans (one_smul R _)
      change C _ = 0 at key
      rw [hCsub, hCsub, hCadd, hC, hC, hC, hC] at key
      have glue := fun (i j : Fin 4) (h : i ≠ j) =>
        ofSurface_plainSurface_glue (rels := dottedNeckRelations R ω)
          (M := DisorientedSmoothing.ofCircles (Fin 4)) X (Equiv.refl _)
          (Cobordism.tube i j h) (P' := Cobordism.tube i j h)
          ((Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun p _ =>
            ComponentData.ext (by simp [atomMap]) rfl rfl)) (htube i j h)
      rw [hsub, hsub, hadd, hmap, hmap, hmap, hmap, one_smul, one_smul, one_smul, one_smul,
        glue _ _ (by decide), glue _ _ (by decide), glue _ _ (by decide), glue _ _ (by decide),
        ← Preadditive.comp_add, ← Preadditive.comp_sub, ← Preadditive.comp_sub, key,
        Limits.comp_zero]

variable (R ω) in
/-- Cobordisms modulo S, T and 4Tu as surfaces modulo the relations of undotted ones. -/
def plainLocalHom (X Y : Smoothing 0) : LocalHom (localRelations R) X Y →ₗ[R]
    ((DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X.Circle) :
        DisorientedLocalCob (dottedNeckRelations R ω)) ⟶
      DisorientedLocalCob.of (DisorientedSmoothing.ofCircles Y.Circle)) :=
  Submodule.liftQ _ (plainLinear (dottedNeckRelations R ω) ∘ₗ
    Finsupp.lmapDomain R R circlesCobordism) fun z hz => by
      refine plainLinear_eq_zero_of_localRelations (S := DisorientedSmoothing.ofCircles X.Circle)
        (T := DisorientedSmoothing.ofCircles Y.Circle) ?_
      induction hz using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [_root_.map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      | mem z hz =>
        obtain ⟨r, hr, W, rfl⟩ := hz
        refine Submodule.subset_span ⟨r, hr, circlesCobordism W, ?_⟩
        rw [glueLocal, glueLocal, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        exact congrArg (Finsupp.mapDomain · r.2) (funext fun P => Cobordism.ext rfl)

/-- A cobordism goes to its surface. -/
theorem plainLocalHom_localClass {X Y : Smoothing 0} (f : Cobordism X Y) :
    plainLocalHom R ω X Y (localClass (localRelations R) f) =
      DisorientedLocalCob.ofSurface (plainSurface (circlesCobordism f)) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp [plainLinear]

/-- Combinations of cobordisms without dots go to combinations of surfaces without dots. -/
theorem plainLocalHom_mem {X Y : Smoothing 0} {x : LocalHom (localRelations R) X Y}
    (hx : x ∈ undottedHom R X Y) : plainLocalHom R ω X Y x ∈ undottedDisorientedHom R ω
      (DisorientedSmoothing.ofCircles X.Circle) (DisorientedSmoothing.ofCircles Y.Circle) := by
  induction hx using Submodule.span_induction with
  | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [_root_.map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, rfl⟩ := ha
    rw [plainLocalHom_localClass]
    exact Submodule.subset_span ⟨_, isUndotted_plainSurface
      (S := DisorientedSmoothing.ofCircles X.Circle)
      (T := DisorientedSmoothing.ofCircles Y.Circle) (f := circlesCobordism f) hf, rfl⟩

/-- Composites go to composites. -/
theorem plainLocalHom_localComp {X Y Z : Smoothing 0} (x : LocalHom (localRelations R) X Y)
    (y : LocalHom (localRelations R) Y Z) :
    plainLocalHom R ω X Z (localComp x y) =
      plainLocalHom R ω X Y x ≫ plainLocalHom R ω Y Z y := by
  have h : (localComp (k := R) (R := localRelations R)).compr₂ (plainLocalHom R ω X Z) =
      (Linear.comp (DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X.Circle) :
          DisorientedLocalCob (dottedNeckRelations R ω))
        (DisorientedLocalCob.of _) (DisorientedLocalCob.of _)).compl₁₂
        (plainLocalHom R ω X Y) (plainLocalHom R ω Y Z) := by
    refine localHom_ext fun f => localHom_ext fun g => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, localComp_localClass,
      plainLocalHom_localClass]
    refine (ofSurface_congr ((isHomeomorphic_plainSurface_comp
      (S := DisorientedSmoothing.ofCircles X.Circle) (T := DisorientedSmoothing.ofCircles Y.Circle)
      (U := DisorientedSmoothing.ofCircles Z.Circle) (circlesCobordism f)
      (circlesCobordism g)).trans ?_).symm).trans (DisorientedLocalCob.ofSurface_comp _ _).symm
    exact isHomeomorphic_plainSurface_of_eq (S := DisorientedSmoothing.ofCircles X.Circle)
      (T := DisorientedSmoothing.ofCircles Z.Circle) (Cobordism.ext rfl)
  exact LinearMap.congr_fun₂ h x y

variable (R ω) in
/-- Bar-Natan's category inside that of Clark, Morrison and Walker: circles without marks, at
shift zero, and surfaces without seams. -/
def plainFunctor : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω where
  obj X := ⟨DisorientedSmoothing.ofCircles X.smoothing.Circle, 0⟩
  map {X Y} x := ⟨plainLocalHom R ω X.smoothing Y.smoothing x.1, plainLocalHom_mem x.2⟩
  map_id X := Subtype.ext <| (plainLocalHom_localClass _).trans <|
    (ofSurface_congr ((isHomeomorphic_plainSurface_of_eq
      (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
      (T := DisorientedSmoothing.ofCircles X.smoothing.Circle)
      (Cobordism.ext rfl)).trans (isHomeomorphic_plainSurface_id
        (DisorientedSmoothing.ofCircles X.smoothing.Circle)))).trans
      ((CategoryTheory.Quotient.functor _).map_id _)
  map_comp x y := Subtype.ext (plainLocalHom_localComp x.1 y.1)

instance : (plainFunctor R ω).Additive where
  map_add {X Y x y} := Subtype.ext (map_add (plainLocalHom R ω X.smoothing Y.smoothing) x.1 y.1)

instance : (plainFunctor R ω).Linear R where
  map_smul {X Y} x c := Subtype.ext (map_smul (plainLocalHom R ω X.smoothing Y.smoothing) c x.1)

/-- A cobordism without dots goes to its surface. -/
theorem plainFunctor_map_ofCobordism {X Y : BarNatan.UndottedCob R 0}
    (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted) :
    (plainFunctor R ω).map (BarNatan.UndottedCob.ofCobordism f hf) =
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj X)
        (Y := (plainFunctor R ω).obj Y) (plainSurface
          (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
          (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) (circlesCobordism f))
        (isUndotted_plainSurface (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
          (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) (f := circlesCobordism f) hf) :=
  Subtype.ext (plainLocalHom_localClass f)

/-- Combinations of degree `n` go to combinations of Euler characteristic `n`. -/
theorem plainFunctor_map_mem_ofEulerChar {n : ℤ} {X Y : BarNatan.UndottedCob R 0} {x : X ⟶ Y}
    (hx : x ∈ BarNatan.UndottedCob.homDegree R n X Y) :
    (plainFunctor R ω).map x ∈ UndottedDisorientedCob.ofEulerChar R ω n _ _ := by
  induction hx using Submodule.span_induction with
  | zero => rw [Functor.map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Functor.map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Functor.map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, hd, rfl⟩ := ha
    refine Submodule.subset_span ⟨_, _, ?_, plainFunctor_map_ofCobordism f hf⟩
    exact (eulerChar_plainSurface (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
      (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) (f := circlesCobordism f)
      hf).trans hd

end Canon.ClarkMorrisonWalker

end
