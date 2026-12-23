import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints
import Canon.MainEquivalence.LinePush

/-!
# Torsors with a frame on a cover

Let `W` be a flat cover of `Y`, locally of finite presentation, and `x` a frame over `W` of a torsor
`E` on `Y`. If `x` changes by elements of a subgroup on the overlaps, it comes from a reduction of
`E` to this subgroup. Maps from `E` that are equivariant along a cocycle are given by the image of
`x`.

## Main results

* `AlgebraicGeometry.hom_ext_of_cover`, `AlgebraicGeometry.existsUnique_desc_of_cover`: maps are
  given on a cover.
* `AlgebraicGeometry.SchemeTorsor.exists_reduction_of_cover`
* `AlgebraicGeometry.SchemeTorsor.exists_cocycleMap_of_cover`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Y W Z : Over B} (w : W ⟶ Y) [Flat w.left] [Surjective w.left]
  [LocallyOfFinitePresentation w.left]

/-- Maps that agree on a cover are equal. -/
theorem hom_ext_of_cover {T : Over B} (π : T ⟶ Y) {f g : T ⟶ Z}
    (h : ∀ {T' : Over B} (b : T' ⟶ T) (a : T' ⟶ W), b ≫ π = a ≫ w → b ≫ f = b ≫ g) : f = g := by
  have hp := ((IsPullback.of_hasPullback π w).map (Over.forget B)).flip
  have : Flat (pullback.fst π w).left := MorphismProperty.of_isPullback hp ‹Flat w.left›
  have : Surjective (pullback.fst π w).left :=
    MorphismProperty.of_isPullback hp ‹Surjective w.left›
  have : LocallyOfFinitePresentation (pullback.fst π w).left :=
    MorphismProperty.of_isPullback hp ‹LocallyOfFinitePresentation w.left›
  exact Over.OverMorphism.ext ((cancel_epi (pullback.fst π w).left).1
    (congrArg CommaMorphism.left (h _ _ pullback.condition)))

/-- **Maps on a cover** that agree on the overlaps come from the base. -/
theorem existsUnique_desc_of_cover (f : W ⟶ Z)
    (hf : ∀ {T : Over B} (a b : T ⟶ W), a ≫ w = b ≫ w → a ≫ f = b ≫ f) :
    ∃! g : Y ⟶ Z, w ≫ g = f := by
  have h {T : Scheme.{u}} (a b : T ⟶ W.left) (e : a ≫ w.left = b ≫ w.left) :
      a ≫ f.left = b ≫ f.left :=
    congrArg CommaMorphism.left (hf (T := Over.mk (a ≫ W.hom)) (Over.homMk a rfl)
      (Over.homMk b (by
        rw [← Over.w w, ← Category.assoc, ← Category.assoc, e]
        rfl))
        (Over.OverMorphism.ext e))
  refine ⟨Over.homMk (EffectiveEpi.desc w.left f.left h) ?_, ?_, fun g hg => ?_⟩
  · rw [← cancel_epi w.left, ← Category.assoc, EffectiveEpi.fac, Over.w, Over.w]
  · exact Over.OverMorphism.ext (EffectiveEpi.fac w.left f.left h)
  · exact Over.OverMorphism.ext (EffectiveEpi.uniq w.left f.left h g.left
      (congrArg CommaMorphism.left hg))

namespace SchemeTorsor

open SieveDescent

variable {P G : Over B} [GrpObj P] [GrpObj G] {E : SchemeTorsor G Y}

/-- The action of a product. -/
theorem lift_mul_act {T : Over B} (z : T ⟶ E.tot) (g g' : T ⟶ G) :
    lift z (g * g') ≫ E.act = lift (lift z g ≫ E.act) g' ≫ E.act :=
  E.action.act_mul z g g'

/-- **A frame on a cover whose changes lie in a subgroup** comes from a reduction to it. -/
theorem exists_reduction_of_cover [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] (j : P ⟶ G) [IsMonHom j] [Mono j] (x : W ⟶ E.tot)
    (hx : x ≫ E.proj = w) (h : ∀ {T : Over B} (a b : T ⟶ W), a ≫ w = b ≫ w →
      ∃ g : T ⟶ P, lift (a ≫ x) (g ≫ j) ≫ E.act = b ≫ x) :
    ∃ (Q : SchemeTorsor P Y) (m : Q.tot ⟶ E.tot) (t : W ⟶ Q.tot), m ≫ E.proj = Q.proj ∧
      Q.act ≫ m = lift (fst Q.tot P ≫ m) (snd Q.tot P ≫ j) ≫ E.act ∧ t ≫ m = x := by
  let R : Sieve Y.left := Sieve.generate (Presieve.singleton w.left)
  have hR : R ∈ Scheme.fppfTopology Y.left := Precoverage.generate_mem_toGrothendieck
    (Scheme.Hom.singleton_mem_fppfPrecoverage w.left)
  have hs (i : R.arrows.category) : ∃ s : member i ⟶ W, s ≫ w = memberι i := by
    obtain ⟨V, s, g, hg', hg⟩ := i.property
    obtain ⟨⟩ := hg'
    exact ⟨Over.homMk s (by rw [← Over.w w, ← Category.assoc]; exact congrArg (· ≫ _) hg),
      Over.OverMorphism.ext hg⟩
  choose s hs using hs
  have hc {i l : R.arrows.category} (a : i ⟶ l) :
      ∃ c : member i ⟶ P, lift (memberMap a ≫ s l ≫ x) (c ≫ j) ≫ E.act = s i ≫ x := by
    simpa using h (memberMap a ≫ s l) (s i) (by rw [Category.assoc, hs, memberMap_memberι, hs])
  choose c hc using @hc
  have hu {T : Over B} {z : T ⟶ E.tot} {g g' : T ⟶ P}
      (e : lift z (g ≫ j) ≫ E.act = lift z (g' ≫ j) ≫ E.act) : g = g' :=
    (cancel_mono j).1 (E.eq_of_lift_comp_act_eq e)
  have hm {i l n : R.arrows.category} (a : i ⟶ l) (b : l ⟶ n) :
      memberMap (a ≫ b) = memberMap a ≫ memberMap b := Over.OverMorphism.ext rfl
  have hm₁ (i : R.arrows.category) : memberMap (𝟙 i) = 𝟙 (member i) := Over.OverMorphism.ext rfl
  have act_mul {T : Over B} (z : T ⟶ E.tot) (g g' : T ⟶ P) : lift z ((g * g') ≫ j) ≫ E.act =
      lift (lift z (g ≫ j) ≫ E.act) (g' ≫ j) ≫ E.act := by
    rw [MonObj.mul_comp, lift_mul_act]
  have act_one {T : Over B} (z : T ⟶ E.tot) : lift z ((1 : T ⟶ P) ≫ j) ≫ E.act = z := by
    rw [MonObj.one_comp]
    exact E.action.act_one_point z
  choose ν hν using fun {i l : R.arrows.category} (a : i ⟶ l) =>
    exists_mapOver_trivial (memberMap a) (c a)
  obtain ⟨Q, e, he⟩ := exists_descended (G := P) hR (fun i => trivial P (member i)) (fun a => ν a)
    (fun i => by
      have h₁ : c (𝟙 i) = 1 := hu ((hc (𝟙 i)).trans (by
        rw [hm₁, Category.id_comp, act_one]))
      rw [hν, h₁, hm₁]
      change _ = 𝟙 (member i ⊗ P)
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one])
    (fun {i l n} a b => by
      have h₁ : c (a ≫ b) = (memberMap a ≫ c b) * c a := hu ((hc (a ≫ b)).trans (by
        rw [act_mul, hm, Category.assoc, Category.assoc, ← comp_lift_assoc, hc b, hc a]))
      rw [hν, hν, hν, h₁, hm]
      dsimp only [trivial]
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc])
  -- the map to `E` and the frame
  let ψ (i : R.arrows.category) : member i ⊗ P ⟶ Q.tot := (e i).hom
  have hψ (i : R.arrows.category) : IsPullback (ψ i) (fst _ _) Q.proj (memberι i) :=
    (e i).isPullback
  let φ (i : R.arrows.category) : member i ⊗ P ⟶ E.tot :=
    lift (fst (member i) P ≫ s i ≫ x) (snd (member i) P ≫ j) ≫ E.act
  have hφ {i l : R.arrows.category} (a : i ⟶ l) : lift (fst (member i) P ≫ memberMap a)
      ((fst (member i) P ≫ c a) * snd (member i) P) ≫ φ l = φ i := by
    dsimp only [φ]
    rw [← hc a, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, act_mul,
      comp_lift_assoc, Category.assoc]
  obtain ⟨m, hm', -⟩ := existsUnique_glue hR Q.proj hψ φ fun {i l} a v h₁ h₂ => by
    have hv : v = (ν a).hom := (e l).isPullback.hom_ext (h₁.trans (he a).symm)
      (h₂.trans (ν a).isPullback.w.symm)
    exact (congrArg (· ≫ φ l) (hv.trans (hν a))).trans (hφ a)
  -- the frame
  let i₀ : R.arrows.category :=
    R.arrows.categoryMk w.left ⟨_, 𝟙 _, _, Presieve.singleton.mk, Category.id_comp _⟩
  let ι₀ : W ⟶ member i₀ := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w w))
  let x₀ : member i₀ ⟶ W := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w w).symm)
  have hx₀ : x₀ ≫ w = memberι i₀ := Over.OverMorphism.ext (Category.id_comp _)
  have hι₀ : ι₀ ≫ x₀ = 𝟙 W := Over.OverMorphism.ext (Category.id_comp _)
  obtain ⟨d, hd⟩ := h (s i₀) x₀ ((hs i₀).trans hx₀.symm)
  refine ⟨Q, m, ι₀ ≫ lift (𝟙 _) d ≫ ψ i₀, ?_, ?_, ?_⟩
  · refine hom_ext_of_isPullback hR Q.proj hψ fun i => ?_
    rw [reassoc_of% hm' i, (hψ i).w]
    dsimp only [φ]
    rw [Category.assoc, E.act_proj, lift_fst_assoc, Category.assoc, Category.assoc, hx, hs]
  · refine hom_ext_of_isPullback hR (fst Q.tot P ≫ Q.proj)
      (fun i => (isPullback_map_fst (ψ i) P).paste_vert (hψ i)) fun i => ?_
    have h₁ : lift (fst (member i ⊗ P) P ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ ψ i =
      lift (fst (member i ⊗ P) P ≫ ψ i) (snd _ _) ≫ Q.act := (e i).act_hom
    have h₂ : lift (fst (member i ⊗ P) P ≫ ψ i) (snd _ _) ≫ lift (fst _ _ ≫ m) (snd _ _ ≫ j) =
        lift (fst _ _ ≫ φ i) (snd _ _ ≫ j) := by
      rw [comp_lift, lift_fst_assoc, lift_snd_assoc, Category.assoc, hm' i]
    rw [← reassoc_of% h₁, hm' i, reassoc_of% h₂]
    dsimp only [φ]
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, act_mul, Category.assoc, comp_lift_assoc,
      Category.assoc]
  · have h₁ : lift (𝟙 _) d ≫ φ i₀ = x₀ ≫ x := by
      dsimp only [φ]
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp, hd]
    rw [Category.assoc, Category.assoc, hm' i₀, h₁, reassoc_of% hι₀]

/-- **A map that is equivariant along a cocycle** is given by the image of a frame on a cover. -/
theorem exists_cocycleMap_of_cover {κ : E.tot ⊗ G ⟶ P} (hκ : E.IsCocycle κ) {Y₀ : Over B}
    {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀} (t : W ⟶ E.tot) (ht : t ≫ E.proj = w) (y : W ⟶ F.tot)
    (hy : y ≫ F.proj = w ≫ q) (h : ∀ {T : Over B} (a b : T ⟶ W) (g : T ⟶ G),
      lift (a ≫ t) g ≫ E.act = b ≫ t →
        lift (a ≫ y) (lift (a ≫ t) g ≫ κ) ≫ F.act = b ≫ y) :
    ∃ m : E.CocycleMap κ q F, t ≫ m.hom = y := by
  let p : W ⊗ G ⟶ E.tot := lift (fst W G ≫ t) (snd W G) ≫ E.act
  have hp : IsPullback (fst W G).left p.left w.left E.proj.left := by
    subst ht
    exact (((isPullback_map_fst t G).paste_horiz E.isPullback).map (Over.forget B)).flip
  have : Flat p.left := MorphismProperty.of_isPullback hp ‹Flat w.left›
  have : Surjective p.left := MorphismProperty.of_isPullback hp ‹Surjective w.left›
  have : LocallyOfFinitePresentation p.left :=
    MorphismProperty.of_isPullback hp ‹LocallyOfFinitePresentation w.left›
  obtain ⟨m, hm, -⟩ := existsUnique_desc_of_cover p
    (lift (fst W G ≫ y) (lift (fst W G ≫ t) (snd W G) ≫ κ) ≫ F.act) fun {T} a b hab => by
      obtain ⟨a, g, rfl⟩ : ∃ a' g, lift a' g = a := ⟨a ≫ fst _ _, a ≫ snd _ _, by simp⟩
      obtain ⟨b, g', rfl⟩ : ∃ b' g', lift b' g' = b := ⟨b ≫ fst _ _, b ≫ snd _ _, by simp⟩
      replace hab : lift (a ≫ t) g ≫ E.act = lift (b ≫ t) g' ≫ E.act := by
        simpa [p, comp_lift_assoc] using hab
      have h₁ : lift (a ≫ t) (g * g'⁻¹) ≫ E.act = b ≫ t := by
        rw [lift_mul_act, hab, ← lift_mul_act, mul_inv_cancel]
        exact E.action.act_one_point _
      have h₂ := hκ (a ≫ t) (g * g'⁻¹) g'
      rw [inv_mul_cancel_right, h₁] at h₂
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd]
      rw [h₂, lift_mul_act, h _ _ _ h₁]
  have key {T : Over B} (a : T ⟶ W) (g : T ⟶ G) : (lift (a ≫ t) g ≫ E.act) ≫ m =
      lift (a ≫ y) (lift (a ≫ t) g ≫ κ) ≫ F.act := by
    have h₁ := lift a g ≫= hm
    simpa [p, comp_lift_assoc] using h₁
  refine ⟨⟨m, hom_ext_of_cover w E.proj fun {T} b a hb => ?_,
    hom_ext_of_cover w (fst _ _ ≫ E.proj) fun {T} b a hb => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := E.exists_lift_comp_act_eq (r := a ≫ t) (s := b) (by
      rw [Category.assoc, ht, hb])
    rw [← Category.assoc, key, Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, hy,
      ← Category.assoc _ E.proj, hb, Category.assoc]
  · obtain ⟨z, g', rfl⟩ : ∃ z g', lift z g' = b := ⟨b ≫ fst _ _, b ≫ snd _ _, by simp⟩
    obtain ⟨g, rfl⟩ := E.exists_lift_comp_act_eq (r := a ≫ t) (s := z) (by
      rw [Category.assoc, ht, ← hb, lift_fst_assoc])
    rw [← Category.assoc, ← lift_mul_act, key, hκ, lift_mul_act, ← key, comp_lift_assoc,
      lift_fst_assoc]
  · have h₁ : lift (𝟙 W ≫ t) 1 ≫ E.act = 𝟙 W ≫ t := E.action.act_one_point _
    have h₂ := key (𝟙 W) 1
    rw [h₁, h _ _ _ h₁] at h₂
    simpa using h₂

end SchemeTorsor

end AlgebraicGeometry

end
