import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.FusedColours

/-!
# The colour of an exterior product is the convolution

A pair of colours of sheaves maps over the convolution to the colour of their exterior product.
This map is cocartesian, and it is natural in the two sheaves.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `SatakeTheory.CoarseFunctor.pairObject_hom_ext`: a map to a pair of colours is given by its parts.
* `SatakeTheory.CoarseFunctor.SheafReading.isStronglyCocartesian_fuseHom`: the map is cocartesian.
* `SatakeTheory.CoarseFunctor.SheafReading.fuseHom_naturality`: it is natural.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators LanglandsTheory
  LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel pairObject actFirstMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Parts

variable {X Y Z : FactorisationOperad.{u}} {u v : X ⟶ Y} {p : Y ⟶ Z} {b : Fin Y.index.card}
  {c : Fin Z.index.card}

/-- Maps with one composite have the same labels where it keeps them. -/
private theorem label_eq_of_comp (h : u ≫ p = v ≫ p) (hc : p.index b = some c)
    (hp : ∀ i i', p.label b c hc i = p.label b c hc i' → i = i') {a : Fin X.index.card}
    (hu : u.index a = some b) (hv : v.index a = some b) (i : (X.colour a).Label) :
    u.label a b hu i = v.label a b hv i := by
  refine hp _ _ ((FactorisationOperad.compLabel_eq u p hu hc i).symm.trans
    (Eq.trans ?_ (FactorisationOperad.compLabel_eq v p hv hc i)))
  have key : ∀ {w w' : X ⟶ Z} (_ : w = w') (hw hw'),
      w.label a c hw i = w'.label a c hw' i := by
    rintro w _ rfl _ _
    rfl
  exact key h (FactorisationOperad.comp_eq_some hu hc) (FactorisationOperad.comp_eq_some hv hc)

/-- Maps with one composite have the same orders where it keeps them. -/
private theorem before_of_comp (h : u ≫ p = v ≫ p) (hc : p.index b = some c)
    (hb : ∀ b', p.index b' = some c → b' = b) (hp : ∀ j b₁ b₂, ¬ p.before c j b₁ b₂)
    (hZ : ∀ j j', (Z.colour c).cluster j j') {j : (Y.colour b).Label} {a a' : Fin X.index.card}
    (hu : u.before b j a a') : v.before b j a a' := by
  obtain ⟨⟨ha, h₁, i, -⟩, ⟨ha', h₁', i', -⟩⟩ := u.meets_of_before b j a a' hu
  have key : (u ≫ p).before c (p.label b c hc j) a a' :=
    ⟨(FactorisationOperad.meets_comp_iff u p).2 ⟨ha, b, h₁, hc, i, hZ _ _⟩,
      (FactorisationOperad.meets_comp_iff u p).2 ⟨ha', b, h₁', hc, i', hZ _ _⟩,
      .inl ⟨b, hc, j, h₁, h₁', hZ _ _, hu⟩⟩
  rw [h] at key
  obtain ⟨-, -, ⟨b', hc', l, -, -, -, hv⟩ | ⟨b₁, b₂, -, -, hlt⟩⟩ := key
  · obtain rfl := hb b' hc'
    rwa [v.before_congr b' j l (p.reflects b' c hc j l (hZ _ _))]
  · exact absurd hlt (hp _ _ _)

end Parts

/-- A position of a pair is determined by the two projections. -/
private theorem option_ext_of_bind : ∀ {x y : Option (Fin 2)},
    x.bind (Fin.cons (some (0 : Fin 1)) fun _ => none) =
      y.bind (Fin.cons (some (0 : Fin 1)) fun _ => none) →
    x.bind (Fin.cons none fun _ => some (0 : Fin 1)) =
      y.bind (Fin.cons none fun _ => some (0 : Fin 1)) → x = y := by
  decide

/-- **A map to a pair of colours** is determined by its two parts. -/
theorem pairObject_hom_ext {X : FactorisationOperad.{u}} {n m : ℕ}
    {u v : X ⟶ (pairObject.{u} n m).points} (h₀ : u ≫ keepFirst n m = v ≫ keepFirst n m)
    (h₁ : u ≫ (actFirstMap n m).points = v ≫ (actFirstMap n m).points) : u = v := by
  refine factorisation_hom_ext (funext fun a =>
    option_ext_of_bind (congrFun (congrArg FactorisationOperad.Hom.index h₀) a)
      (congrFun (congrArg FactorisationOperad.Hom.index h₁) a)) (fun a (b : Fin 2) h h' i => ?_)
    fun (b : Fin 2) j a a' _ _ h => ?_
  · match b with
    | 0 =>
      exact label_eq_of_comp h₀ (b := (0 : Fin 2)) (c := (0 : Fin 1)) rfl
        (by exact fun _ _ h => h) h h' i
    | 1 =>
      exact label_eq_of_comp h₁ (b := (1 : Fin 2)) (c := (0 : Fin 1)) rfl
        (by exact fun _ _ h => h) h h' i
  · match b with
    | 0 =>
      refine before_of_comp h₀ (c := (0 : Fin 1)) rfl (fun (b : Fin 2) hb => ?_) (fun _ _ _ h => h)
        (fun _ _ => trivial) h
      match b with
      | 0 => rfl
      | 1 => exact nomatch hb
    | 1 =>
      refine before_of_comp h₁ (c := (0 : Fin 1)) rfl (fun (b : Fin 2) hb => ?_) (fun _ _ _ h => h)
        (fun _ _ => trivial) h
      match b with
      | 1 => rfl
      | 0 => exact nomatch hb

namespace SheafReading

open NewLabels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)
  {Z Z' : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T T' : 𝒳}
  (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z)
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}
  {a : T ⟶ (R.colour Z.1.card).obj A} {b : T ⟶ (R.colour Z.2.card).obj B}

/-- An arrow between pairs of colours lies over a map of labels if its parts do. -/
theorem isHomLift_of_parts {a' : 𝒳} {b' : 𝒳} (t : Z ⟶ Z') {k : T ⟶ T'}
    (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z) {f : T' ⟶ a'} {g : T' ⟶ b'}
    (hf : P.IsHomLift (keepLabels.app Z') f) (hg : P.IsHomLift (keepFurther.app Z') g)
    (hf' : P.IsHomLift (keepLabels.app Z ≫ NewLabels.colour.map t.1) (k ≫ f))
    (hg' : P.IsHomLift (keepFurther.app Z ≫ NewLabels.colour.map t.2) (k ≫ g)) :
    P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map t) k := by
  have h' : P.obj T' = (besideColour ⋙ LabelledOperator.colours).obj Z' :=
    IsHomLift.domain_eq P (keepLabels.app Z') f
  have h₀ : (besideColour ⋙ LabelledOperator.colours).map t ≫ keepLabels.app Z' =
      (eqToHom h.symm ≫ P.map k ≫ eqToHom h') ≫ keepLabels.app Z' := by
    rw [keepLabels.naturality]
    refine (IsHomLift.fac P (keepLabels.app Z ≫ NewLabels.colour.map t.1) (k ≫ f)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (IsHomLift.fac P (keepLabels.app Z') f).symm)
    simp
  have h₁ : (besideColour ⋙ LabelledOperator.colours).map t ≫ keepFurther.app Z' =
      (eqToHom h.symm ≫ P.map k ≫ eqToHom h') ≫ keepFurther.app Z' := by
    rw [keepFurther.naturality]
    refine (IsHomLift.fac P (keepFurther.app Z ≫ NewLabels.colour.map t.2) (k ≫ g)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (IsHomLift.fac P (keepFurther.app Z') g).symm)
    simp
  exact IsHomLift.of_fac P _ _ h h' (pairObject_hom_ext h₀ h₁)

/-- Identifications are universal. -/
private theorem isUniversalArrow_eqToHom {E : Type*} [Category* E] (p : E ⥤ FinPtd.{u + 1})
    {x y : E} (h : x = y) : IsUniversalArrow p (eqToHom h) :=
  isUniversalArrow_of_isIso _

/-- Isomorphisms of colours are universal. -/
private theorem isUniversalArrow_iso {E : Type*} [Category* E] {p : E ⥤ FinPtd.{u + 1}}
    {x y : Colour p} (i : x ≅ y) : IsUniversalArrow p i.hom.1 :=
  isUniversalArrow_of_isIso (Functor.Fiber.fiberInclusion.mapIso i).hom

/-- The colour of the exterior product is the convolution. -/
theorem isStronglyCocartesian_fuseHom (ha : P.IsStronglyCocartesian (keepLabels.app Z) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app Z) b) :
    P.IsStronglyCocartesian (convolve.app Z) (R.fuseHom h ha.toIsHomLift hb.toIsHomLift).total := by
  obtain ⟨hbase, hread⟩ := (R.existsUnique_fuse h ha.toIsHomLift hb.toIsHomLift).choose_spec.1
  have key := R.isStronglyCocartesian_of_read (φ := R.fuseHom h ha.toIsHomLift hb.toIsHomLift) (by
    have h₁ : IsUniversalArrow (O _) (R.readFirst h ha.toIsHomLift) :=
      (R.isUniversalArrow_read _ (by exact ha)).comp (isUniversalArrow_eqToHom _ _)
    have h₂ : IsUniversalArrow (O _) (R.readSecond h hb.toIsHomLift) :=
      (R.isUniversalArrow_read _ (by exact hb)).comp (isUniversalArrow_eqToHom _ _)
    exact hread ▸ ((isUniversalArrow_combine _ _ h₂ h₁).comp
      (isUniversalArrow_iso _)).comp (isUniversalArrow_eqToHom _ _))
  exact (congrArg (fun f => P.IsStronglyCocartesian f.1
    (R.fuseHom h ha.toIsHomLift hb.toIsHomLift).total) hbase).mp key

/-- The reading of a map of colours at other labels is its pullback. -/
theorem read_relabel_map {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))} (f : A ⟶ B) :
    (R.read n).map ((relabelObjects φ).map ((R.point m).map f)) =
      eqToHom (R.read_relabel_point φ A) ≫ (R.sheaf n).functor.map ((sheafRelabel φ).map f).1 ≫
        eqToHom (R.read_relabel_point φ B).symm := by
  have h₁ := Functor.congr_hom (R.relabel_read φ) ((R.point m).map f)
  have h₂ := congrArg (R.pull φ).functor.map (R.read_map_point f)
  have h₃ := Functor.congr_hom (R.sheaf_pull φ) f.1
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h₂
  rw [Functor.comp_map, Functor.comp_map] at h₁ h₃
  rw [h₁, h₂, h₃]
  simp
  rfl

/-- Readings at other labels are natural. -/
theorem read_comp_relabel {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))} {f : A ⟶ B}
    {x y : Functor.BaseChange (CommonLabels.forget (Fin (n + 1))) P} {K : x ⟶ y}
    {S : x ⟶ (relabelObjects φ).obj ((R.point m).obj A)}
    {S' : y ⟶ (relabelObjects φ).obj ((R.point m).obj B)}
    (h : S ≫ (relabelObjects φ).map ((R.point m).map f) = K ≫ S') :
    ((R.read n).map S ≫ eqToHom (R.read_relabel_point φ A)) ≫
        (R.sheaf n).functor.map ((sheafRelabel φ).map f).1 =
      (R.read n).map K ≫ (R.read n).map S' ≫ eqToHom (R.read_relabel_point φ B) := by
  have e := congrArg (R.read n).map h
  rw [Functor.map_comp, Functor.map_comp, R.read_relabel_map] at e
  rw [← Category.assoc ((R.read n).map K), ← e]
  simp

/-- Combinations, followed by the comparison of tensor products, are natural. -/
private theorem combine_comparison {E E' : Type*} [Category* E] [Category* E']
    {p : E ⥤ FinPtd.{u + 1}} {p' : E' ⥤ FinPtd.{u + 1}} (hp : IsOperatorCategory p)
    (hp' : IsOperatorCategory p') (F : OperatorMap p p') {x x' y y' : Colours hp} (s : x ⟶ x')
    (t : y ⟶ y') {c d : E'} {K : c ⟶ d} {i : c ⟶ (F.colour x).1} {j : c ⟶ (F.colour y).1}
    (H : Operators.Disjoint (selection i) (selection j)) {i' : d ⟶ (F.colour x').1}
    {j' : d ⟶ (F.colour y').1} (H' : Operators.Disjoint (selection i') (selection j'))
    (hi : i ≫ F.functor.map s.1 = K ≫ i') (hj : j ≫ F.functor.map t.1 = K ≫ j') :
    (combine hp' i j H ≫ (tensorComparison hp hp' F x y).hom.1) ≫ F.functor.map (s ⊗ₘ t).1 =
      K ≫ combine hp' i' j' H' ≫ (tensorComparison hp hp' F x' y').hom.1 := by
  have e := congrArg Subtype.val (tensorComparison_natural hp hp' F s t)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ (tensorComparison hp hp' F x' y').hom.1) ?_
  exact (combine_tensorMap hp' i j H _ _).trans ((combine_congr hp' hi hj _).trans
    (comp_combine hp' K i' j' H').symm)

/-- Squares do not see identifications. -/
private theorem comp_eqToHom_of_comm {E : Type*} [Category* E] {v w x x' y z : E} {r : v ⟶ x}
    {m : x ⟶ y} {K : v ⟶ w} {r' : w ⟶ y} (h : r ≫ m = K ≫ r') {e : x = x'} {e' : x' = x}
    {e'' : y = z} : (r ≫ eqToHom e) ≫ eqToHom e' ≫ m ≫ eqToHom e'' = K ≫ r' ≫ eqToHom e'' := by
  subst e e''
  simpa using h

/-- Convolution is natural in the sheaves. -/
theorem fuseHom_naturality (ha : P.IsHomLift (keepLabels.app Z) a)
    (hb : P.IsHomLift (keepFurther.app Z) b)
    (h' : P.obj T' = (besideColour ⋙ LabelledOperator.colours).obj Z)
    {A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
    {B' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}
    {a' : T' ⟶ (R.colour Z.1.card).obj A'} {b' : T' ⟶ (R.colour Z.2.card).obj B'}
    (ha' : P.IsHomLift (keepLabels.app Z) a') (hb' : P.IsHomLift (keepFurther.app Z) b')
    {k : T ⟶ T'} {f : A ⟶ A'} {g : B ⟶ B'} (hf : a ≫ (R.colour _).map f = k ≫ a')
    (hg : b ≫ (R.colour _).map g = k ≫ b') :
    (R.fuseHom h ha hb).total ≫
        (R.colour _).map ((sheafRelabel _).map g ⊗ₘ (sheafRelabel _).map f) =
      k ≫ (R.fuseHom h' ha' hb').total := by
  have hk : P.IsHomLift (𝟙 ((besideColour ⋙ LabelledOperator.colours).obj Z)) k := by
    refine ((besideColour ⋙ LabelledOperator.colours).map_id Z) ▸
      isHomLift_of_parts (𝟙 Z) h ha' hb' ?_ ?_
    · have : P.IsHomLift (𝟙 ((CategoryTheory.Prod.fst _ _ ⋙ NewLabels.colour).obj Z))
          ((R.colour _).map f) := R.isHomLift_colour f
      rw [← hf]
      exact (NewLabels.colour.map_id Z.1).symm ▸ IsHomLift.comp P (keepLabels.app Z) (𝟙 _) a _
    · have : P.IsHomLift (𝟙 ((CategoryTheory.Prod.snd _ _ ⋙ NewLabels.colour).obj Z))
          ((R.colour _).map g) := R.isHomLift_colour g
      rw [← hg]
      exact (NewLabels.colour.map_id Z.2).symm ▸ IsHomLift.comp P (keepFurther.app Z) (𝟙 _) b _
  let K : SheafReading.pairObject h ⟶ SheafReading.pairObject h' := ⟨𝟙 _, k, hk⟩
  have h₁ : R.readSecond h hb ≫ (R.sheaf _).functor.map ((sheafRelabel _).map g).1 =
      (R.read _).map K ≫ R.readSecond h' hb' := by
    refine R.read_comp_relabel ?_
    exact Functor.BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) hg
  have h₂ : R.readFirst h ha ≫ (R.sheaf _).functor.map ((sheafRelabel _).map f).1 =
      (R.read _).map K ≫ R.readFirst h' ha' := by
    refine R.read_comp_relabel ?_
    exact Functor.BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) hf
  have key : R.fuseHom h ha hb ≫
      (R.point _).map ((sheafRelabel _).map g ⊗ₘ (sheafRelabel _).map f) =
        K ≫ R.fuseHom h' ha' hb' := by
    obtain ⟨hb₁, hr₁⟩ := (R.existsUnique_fuse h ha hb).choose_spec.1
    obtain ⟨hb₂, hr₂⟩ := (R.existsUnique_fuse h' ha' hb').choose_spec.1
    refine (R.existsUnique_hom _ (R.isHomLift_read (K ≫ R.fuseHom h' ha' hb'))).unique
      ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · exact (Category.comp_id _).trans (hb₁.trans (hb₂.symm.trans (Category.id_comp _).symm))
    · rw [Functor.map_comp, Functor.map_comp, R.read_map_point]
      refine (congrArg (· ≫ _) hr₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hr₂).symm)
      have h₃ : R.readFuse h ha hb ≫
          (R.sheaf _).functor.map ((sheafRelabel _).map g ⊗ₘ (sheafRelabel _).map f).1 =
            (R.read _).map K ≫ R.readFuse h' ha' hb' :=
        combine_comparison _ _ _ _ _ _ _ h₁ h₂
      exact comp_eqToHom_of_comm h₃
  exact congrArg Functor.BaseChange.Hom.total key

end SheafReading

end SatakeTheory.CoarseFunctor

end
