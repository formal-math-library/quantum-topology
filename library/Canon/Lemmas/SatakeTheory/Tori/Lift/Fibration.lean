import Canon.Lemmas.SatakeTheory.Tori.Lift.Inner
import Canon.Lemmas.SatakeTheory.Tori.Lift.SectionFamily

/-!
# Sections along a fibred category form a coCartesian fibration

Let `π : D ⥤ O` be a fibred category and `p : E ⟶ N(D)` a coCartesian fibration.  The sections
of `p` over the fibres of `π` form a coCartesian fibration over `N(O)`: an edge that sends
cartesian arrows to coCartesian edges is coCartesian (Lurie, *Higher topos theory*, Corollary
3.2.2.13).

## Main definitions and results

* `SatakeTheory.SectionFamily.IsTransport`: edges that send cartesian arrows to coCartesian edges.
* `SatakeTheory.SectionFamily.IsTransport.isCoCartesianEdge`
* `SatakeTheory.SectionFamily.isCoCartesianFibration_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite FieldTheoryResults
  InfinityCat

namespace SatakeTheory.SectionFamily

open LevelCategory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {n : ℕ} {E : SSet.{u}} {p : E ⟶ nerve D}

section Horn

variable (c : ComposableArrows O n) (π : D ⥤ O) (i : Fin (n + 1))

/-- The chains that miss a level lie over the horn. -/
def toHorn : (missing c π i : SSet.{u}) ⟶ (Λ[n, i] : SSet.{u}) :=
  Subcomplex.lift ((missing c π i).ι ≫ toSimplex c π) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)

variable {c π i} {f : (Λ[n, i] : SSet.{u}) ⟶ sectionFamily (nerveMap π) p}
  (hf : f ≫ proj (nerveMap π) p = Λ[n, i].ι ≫ chainMap c)

include hf in
theorem toHorn_comp : (toHorn c π i ≫ f) ≫ proj (nerveMap π) p =
    ((missing c π i).ι ≫ nerveMap (StrictPullback.π₂ c π)) ≫ nerveMap π := by
  rw [Category.assoc, hf, Category.assoc, ← toSimplex_comp_chainMap]
  rfl

/-- The values of a horn of the family of sections. -/
def hornValue : (missing c π i : SSet.{u}) ⟶ E :=
  valueMap (toHorn c π i ≫ f) ((missing c π i).ι ≫ nerveMap (StrictPullback.π₂ c π))
    (toHorn_comp hf)

theorem hornValue_comp : hornValue hf ≫ p =
    (missing c π i).ι ≫ nerveMap (StrictPullback.π₂ c π) :=
  valueMap_comp _ _ _

variable {G : nerve (LevelCategory c π) ⟶ E} (hGp : G ≫ p = nerveMap (StrictPullback.π₂ c π))

/-- The simplex of the family of sections given by its values. -/
def ofValues : Δ[n] ⟶ sectionFamily (nerveMap π) p :=
  lift (ofPairs c π ≫ G) (by
    rw [Category.assoc, hGp]
    exact congrArg (· ≫ (matchedPairs (chainMap c) (nerveMap π)).ι ≫ snd _ _)
      (ofPairs_toPairs c π))

/-- A simplex with the values of a horn extends it. -/
theorem ι_comp_ofValues (hG : (missing c π i).ι ≫ G = hornValue hf) :
    Λ[n, i].ι ≫ ofValues hGp = f := by
  refine ι_comp_lift _ f hf fun {k} z hz y h h' => ?_
  let q : (nerve (LevelCategory c π)).obj k := (ofPairs c π).app k ⟨(z, y), h⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (ofPairs_toPairs c π) k) ⟨(z, y), h⟩
  have e₁ : (toSimplex c π).app k q = z := congrArg (fun w => w.1.1) e
  have e₂ : (nerveMap (StrictPullback.π₂ c π)).app k q = y := congrArg (fun w => w.1.2) e
  have hq : q ∈ (missing c π i).obj k := (congrArg (· ∈ _) e₁).mpr hz
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG k) ⟨q, hq⟩).trans ?_
  exact eval_congr (congrArg (f.app k) (Subtype.ext e₁)) e₂
    (app_eq_of_comp_eq (toHorn_comp hf) ⟨q, hq⟩) _

end Horn

variable {π : D ⥤ O}

/-- Over an inner fibration the family of sections is an inner fibration. -/
theorem innerFibration_proj [π.IsFibered] (hp : InnerFibration p) :
    InnerFibration (proj (nerveMap π) p) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : ComposableArrows O (n + 2), chainMap c = g :=
    ⟨SSet.yonedaEquiv g, SSet.yonedaEquiv.symm_apply_apply g⟩
  have := innerAnodyneExtensions_missing c π (i := i) (Fin.ne_zero_of_lt h0) (Fin.ne_of_lt hn)
  have := this p (mem_innerFibrations p)
  have sq' : CommSq (hornValue sq.w) (missing c π i).ι p (nerveMap (StrictPullback.π₂ c π)) :=
    ⟨hornValue_comp sq.w⟩
  exact ⟨⟨{ l := ofValues sq'.fac_right
            fac_left := ι_comp_ofValues sq.w sq'.fac_right sq'.fac_left
            fac_right := lift_proj _ _ }⟩⟩

/-- An edge of the family of sections is a *transport* if it sends cartesian arrows to coCartesian
edges. -/
def IsTransport (e : (sectionFamily (nerveMap π) p) _⦋1⦌) : Prop :=
  ∀ {x y : D} (f : x ⟶ y) (h), π.IsCartesian (π.map f) f →
    IsCoCartesianEdge p (eval e (ComposableArrows.mk₁ f) h)

/-- A cartesian arrow over some arrow is cartesian over its image. -/
theorem isCartesian_map {R S : O} (φ : R ⟶ S) {x y : D} (f : x ⟶ y) (h : π.IsCartesian φ f) :
    π.IsCartesian (π.map f) f := by
  subst_hom_lift π φ f
  exact h

/-- A cartesian arrow over its image is cartesian over every arrow that it lifts. -/
theorem isCartesian_of_map {R S : O} (φ : R ⟶ S) {x y : D} (f : x ⟶ y) [π.IsHomLift φ f]
    (h : π.IsCartesian (π.map f) f) : π.IsCartesian φ f := by
  subst_hom_lift π φ f
  exact h

/-- **Transports are coCartesian.** -/
theorem IsTransport.isCoCartesianEdge [π.IsFibered] (hp : IsCoCartesianFibration p)
    {e : (sectionFamily (nerveMap π) p) _⦋1⦌} (he : IsTransport e) :
    IsCoCartesianEdge (proj (nerveMap π) p) e := by
  intro n σ₀ τ h hσ₀
  obtain ⟨c, rfl⟩ : ∃ c : ComposableArrows O (n + 2), chainMap c = τ :=
    ⟨SSet.yonedaEquiv τ, SSet.yonedaEquiv.symm_apply_apply τ⟩
  obtain ⟨G, hG, hGp, -⟩ := exists_extension_missing_zero (c := c) hp (hornValue h)
    (hornValue_comp h) (fun {x y} f hf hx hy hcart => by
      have e₁ : (toHorn c π 0).app (op ⦋1⦌) ⟨_, hf⟩ = hornInitialEdge n := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
        match i with
        | 0 => exact hx
        | 1 => exact hy
      have e₂ : (nerveMap (StrictPullback.π₂ c π)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          (ComposableArrows.mk₁ f.snd : (nerve D) _⦋1⦌) := nerveMap_app_mk₁ _ f
      have h₁ := app_eq_of_comp_eq (toHorn_comp h) ⟨_, hf⟩
      have h₂ : (nerveMap π).app (op ⦋1⦌) (ComposableArrows.mk₁ f.snd) =
          (proj (nerveMap π) p).app _ e :=
        ((congrArg ((nerveMap π).app (op ⦋1⦌)) e₂).symm.trans h₁).trans
          (congrArg ((proj (nerveMap π) p).app _) ((congrArg (σ₀.app _) e₁).trans hσ₀))
      exact (congrArg (IsCoCartesianEdge p) (eval_congr ((congrArg (σ₀.app _) e₁).trans hσ₀) e₂
        h₁ h₂)).mpr (he f.snd h₂ (isCartesian_map _ _ hcart)))
  exact ⟨ofValues hGp, ι_comp_ofValues h hGp hG, lift_proj _ _⟩

/-- **Transports exist.** -/
theorem exists_isTransport [π.IsFibered] (hp : IsCoCartesianFibration p)
    (x : (sectionFamily (nerveMap π) p) _⦋0⦌) (f : (nerve O) _⦋1⦌)
    (hf : (nerve O).δ 1 f = (proj (nerveMap π) p).app _ x) :
    ∃ e : (sectionFamily (nerveMap π) p) _⦋1⦌, (sectionFamily (nerveMap π) p).δ 1 e = x ∧
      (proj (nerveMap π) p).app _ e = f ∧ IsTransport e := by
  let c : ComposableArrows O 1 := f
  have h : (SSet.const x : (Λ[1, 0] : SSet.{u}) ⟶ _) ≫ proj (nerveMap π) p =
      Λ[1, 0].ι ≫ chainMap c := horn_one_zero_hom_ext (by
    refine Eq.trans ?_ (yonedaEquiv_symm_app_zero f).symm
    rw [hf, const_comp]
    exact const_app_vertex _ _)
  obtain ⟨G, hG, hGp, hGc⟩ := exists_extension_missing_zero (c := c) hp (hornValue h)
    (hornValue_comp h) (fun {a b} φ hφ _ hb _ => by
      obtain ⟨l, hl, hl'⟩ := mem_missing_iff.1 hφ
      exact absurd (hb.trans (Fin.eq_one_of_ne_zero l hl).symm) (hl' 1))
  have hF := ι_comp_ofValues h hGp hG
  refine ⟨SSet.yonedaEquiv (ofValues hGp), ?_, ?_, fun {a b} g hg hcart => ?_⟩
  · refine (δ_one_yonedaEquiv _).trans ?_
    exact (congrArg (fun φ => φ.app _ hornZeroVertex) hF).trans (const_app_vertex _ _)
  · exact SSet.yonedaEquiv.apply_symm_apply f
  · let z : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    have hz : (z, (ComposableArrows.mk₁ g : (nerve D) _⦋1⦌)) ∈
        (matchedPairs (chainMap c) (nerveMap π)).obj (op ⦋1⦌) := mem_matchedPairs.2 hg.symm
    have h₁ := eval_lift (g := ofPairs c π ≫ G) (hg := by
      rw [Category.assoc, hGp]
      exact congrArg (· ≫ (matchedPairs (chainMap c) (nerveMap π)).ι ≫ snd _ _)
        (ofPairs_toPairs c π)) z (ComposableArrows.mk₁ g) hg hz
    refine (congrArg (IsCoCartesianEdge p) h₁).mpr ?_
    let q : ComposableArrows (LevelCategory c π) 1 := (ofPairs c π).app _ ⟨_, hz⟩
    have hmk (r : ComposableArrows (LevelCategory c π) 1) :
        r = ComposableArrows.mk₁ (r.map' 0 1) := ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (fun r : (nerve (LevelCategory c π)) _⦋1⦌ =>
      IsCoCartesianEdge p (G.app _ r)) (hmk q)).mpr (hGc _ rfl rfl ?_)
    exact isCartesian_of_map _ _ hcart

/-- **Sections along a fibred category form a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj [π.IsFibered] (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (proj (nerveMap π) p) :=
  ⟨innerFibration_proj hp.1, fun x f hf => by
    obtain ⟨e, h₁, h₂, h₃⟩ := exists_isTransport hp x f hf
    exact ⟨e, h₁, h₂, h₃.isCoCartesianEdge hp⟩⟩

end SatakeTheory.SectionFamily
