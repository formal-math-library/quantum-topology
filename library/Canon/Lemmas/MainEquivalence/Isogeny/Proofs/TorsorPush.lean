import Canon.Lemmas.MainEquivalence.Centre.Proofs.SplitCharts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces
import Canon.MainEquivalence.TorsorPoint

/-!
# Direct images from torsor points

Let the maps out of a point of a prestack in groupoids be a pseudo-torsor under a finite group in
the centre.  Then maps into the value at this point of the direct image of a crystal are families of
maps into the crystal, one for each element of the group.  The direct image is zero at the points
that do not meet the torsor point.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversal_coproduct`: direct images from a smooth chart.
* `ComplementaryLemmas.IsPseudoTorsorPoint.exists_couniversal`: direct images from a torsor point.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor ComplementaryLemmas

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {a : X.obj}

/-- **Direct images from a smooth chart** at a point that has a coproduct with it. -/
theorem exists_couniversal_coproduct (ha : HasSmoothElements (coyoneda.obj (op a))) {b c : X.obj}
    {m : b ⟶ c} {n : a ⟶ c}
    (h : ∀ {y : X.obj} (f : b ⟶ y) (g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (Z : crystalsAt a) :
    ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (valuesAt a).obj M ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ M => (valuesAt a).map f ≫ ε) ∧
      ∀ V, Function.Bijective fun f : V ⟶ (valuesAt b).obj M =>
        (crystalsAlong m).map f ≫ eqToHom (CategoryTheory.Functor.congr_obj
          ((valuesAt_comp_crystalsAlong m).trans (valuesAt_comp_crystalsAlong n).symm) M) ≫
            (crystalsAlong n).map ε := by
  have := quasicategory_dgAlgebra k
  have w : deRhamMap (pointChartMap n) ≫ deRhamMap (elementsProj X (coyoneda.obj (op a))) =
      deRhamMap (pointChartMap m) ≫ deRhamMap (elementsProj X (coyoneda.obj (op b))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  exact exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
    (hasPointwisePushforward_elementsProj X ha)
    (Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (isPullback_pointChartMap h) w) w) w Z

variable {Γ : Type*} [Group Γ] {ρ : Γ →* X.baseCenter} (ha : IsPseudoTorsorPoint ρ a) {c : X.obj}
  {m m' : a ⟶ c} (hc : ∀ {z : X.obj} (f g : a ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g)

include ha hc in
/-- **Crystals on the coproduct of a torsor point with itself**: maps are families. -/
theorem _root_.ComplementaryLemmas.IsPseudoTorsorPoint.bijective_map [Finite Γ] {i : Γ → (c ⟶ a)}
    (hi : ∀ γ, m ≫ i γ = 𝟙 a) (hi' : ∀ γ, m' ≫ i γ = (ρ γ).1.app a) (K K' : crystalsAt c) :
    Function.Bijective fun (f : K ⟶ K') γ => (crystalsAlong (i γ)).map f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  have hm (γ : Γ) {x : X.obj} (g : a ⟶ x) : m ≫ i γ ≫ g = g := by
    rw [← assoc, hi, id_comp]
  have hm' (γ : Γ) {x : X.obj} (g : a ⟶ x) : m' ≫ i γ ≫ g = g ≫ (ρ γ).1.app x := by
    rw [← assoc, hi']
    exact ((ρ γ).1.naturality g).symm
  have hcancel (γ : Γ) {x : X.obj} {g g' : a ⟶ x} (h : i γ ≫ g = i γ ≫ g') : g = g' := by
    rw [← hm γ g, h, hm]
  have hdisj {γ δ : Γ} {x y : X.obj} (hy : Nontrivial (X.p.obj y)) {g : a ⟶ x} {g' : a ⟶ y}
      {f : x ⟶ y} (h : (i γ ≫ g) ≫ f = i δ ≫ g') : γ = δ := by
    rw [assoc] at h
    have h₁ : g ≫ f = g' := by rw [← hm γ (g ≫ f), h, hm]
    rw [h₁] at h
    have h₂ : g' ≫ (ρ γ).1.app y = g' ≫ (ρ δ).1.app y := by rw [← hm', h, hm']
    have hmul (γ : Γ) : (ρ (δ⁻¹ * γ)).1.app y = (ρ γ).1.app y ≫ (ρ δ⁻¹).1.app y := by
      rw [map_mul]
      rfl
    refine (inv_mul_eq_one.1 (ha.eq_one hy g' ?_)).symm
    rw [hmul, ← assoc, h₂, assoc, ← hmul, inv_mul_cancel, map_one]
    exact comp_id g'
  have hcov {x y : X.obj} {t : c ⟶ x} {φ : x ⟶ y} {γ : Γ}
      (h : (m' ≫ t) ≫ φ = (m ≫ t) ≫ φ ≫ (ρ γ).1.app y) : i γ ≫ m ≫ t ≫ φ = t ≫ φ := by
    refine (hc (m ≫ t ≫ φ) (m' ≫ t ≫ φ)).unique ⟨hm _ _, ?_⟩ ⟨rfl, rfl⟩
    rw [hm', ← assoc m', h]
    simp only [assoc]
  let P : crystalsAt c ⥤ (Fin n → crystalsAt a) :=
    Functor.pi' fun j => crystalsAlong (i (e.symm j))
  have : P.IsEquivalence := SatakeTheory.Tori.isEquivalence_pi'_sheafPullback
    (fun j => pointChartMap (i (e.symm j)))
    (fun j z z' _ _ => ⟨fun f g h => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h :),
      fun f => ⟨CategoryOfElements.homMk _ _ f.1
        (hcancel (e.symm j) ((assoc _ _ _).symm.trans f.2)), CategoryOfElements.ext _ _ _ rfl⟩⟩)
    (fun j j' z z' _ h ⟨f⟩ => e.symm.injective (hdisj h f.2)) fun y _ => by
      obtain ⟨n', e', z, he, h⟩ := ha.exists_idempotents (m ≫ y.2) (m' ≫ y.2)
      exact ⟨n', e', he, fun l b φ _ hb => ⟨e (z l), ⟨b.1, m ≫ y.2 ≫ φ.1⟩,
        ⟨CategoryOfElements.homMk _ _ (𝟙 _) ((comp_id _).trans
          ((congrArg (i · ≫ _) (e.symm_apply_apply _)).trans ((hcov (h l φ.1 hb)).trans φ.2)))⟩⟩⟩
  refine ⟨fun f g h => P.map_injective (funext fun j => congrFun h (e.symm j)), fun w => ?_⟩
  obtain ⟨f, hf⟩ := P.map_surjective fun j => w (e.symm j)
  refine ⟨f, funext fun γ => ?_⟩
  obtain ⟨j, rfl⟩ := e.symm.surjective γ
  exact congrFun hf j

/-- Crystals over the zero ring are zero. -/
theorem isZero_crystalsAt [Subsingleton (X.p.obj a)] (K : crystalsAt a) : IsZero K := by
  let P (i : Empty) : ClassicalPrestack k := i.elim
  let F (i : Empty) : (P i).toBasedCategory ⥤ᵇ
    (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory := i.elim
  let G := Functor.pi' fun i => Prestack.sheafPullback (deRhamMap (F i))
  have : G.IsEquivalence := SatakeTheory.Tori.isEquivalence_pi'_sheafPullback F (fun i => i.elim)
    (fun i => i.elim) fun y _ => ⟨0, Fin.elim0, ⟨⟨fun i => i.elim0, fun {i} => i.elim0⟩, by
      have h := congrArg (X.p.map y.2).hom (Subsingleton.elim (0 : X.p.obj a) 1)
      rw [map_zero, map_one] at h
      exact (Fin.sum_univ_zero _).trans h⟩, fun l => l.elim0⟩
  exact (IsZero.iff_id_eq_zero K).2 (G.map_injective (funext fun i => i.elim))

/-- **Direct images from a torsor point split over the group.** -/
theorem _root_.ComplementaryLemmas.IsPseudoTorsorPoint.exists_couniversal [Finite Γ]
    (ha : IsPseudoTorsorPoint ρ a) (Z : crystalsAt a) :
    ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (valuesAt a).obj M ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ M => (valuesAt a).map f ≫ ε) ∧
      (∀ V, Function.Bijective fun (g : V ⟶ (valuesAt a).obj M) (z : Γ) =>
        g ≫ (valuesAt a).map ((crystalAction X (ρ z)).app M) ≫ ε) ∧
      ∀ b : X.obj, (∀ {x : X.obj}, (a ⟶ x) → (b ⟶ x) → Subsingleton (X.p.obj x)) →
        IsZero ((valuesAt b).obj M) := by
  obtain ⟨c, m, m', -, hc⟩ := ha.hasSmoothElements a
  replace hc {z : X.obj} (f g : a ⟶ z) : ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g := hc f g
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_coproduct ha.hasSmoothElements hc Z
  choose i hi using fun γ => (hc (𝟙 a) ((ρ γ).1.app a)).exists
  choose ν hν using fun γ => exists_iso_crystalsAlong_centre (ρ γ) a
  refine ⟨M, ε, h₁, fun V => ?_, fun b hb => ?_⟩
  · refine bijective_family_of_baseChange (Q := valuesAt a) (S := 𝟭 (crystalsAt a))
      (R := valuesAt a) (N := crystalsAlong m') (U := fun γ => crystalsAlong ((ρ γ).1.app a))
      (I := fun γ => crystalsAlong (i γ)) (J := crystalsAlong m) (J' := crystalsAlong m')
      (Functor.comp_id _) (Functor.id_comp _) (fun γ => ?_) (fun γ => ?_) ν
      (t := fun γ => (crystalAction X (ρ γ)).app M) (fun γ => ?_) (fun γ => hν γ M)
      (ha.bijective_map hc (fun γ => (hi γ).1) (fun γ => (hi γ).2) ((crystalsAlong m).obj V)
        ((crystalsAlong m').obj Z)) ε (h₂ V)
    · rw [crystalsAlong_comp, (hi γ).1, crystalsAlong_id]
    · exact (crystalsAlong_comp m' (i γ)).trans (congrArg crystalsAlong (hi γ).2)
    · refine (CatCenter.mul_app (crystalAction X (ρ γ)) (crystalAction X (ρ γ⁻¹)) M).symm.trans ?_
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      rfl
  · obtain ⟨c', n, n', -, hc'⟩ := ha.hasSmoothElements b
    have := hb n' n
    obtain ⟨M', ε', h₁', h₂'⟩ := exists_couniversal_coproduct ha.hasSmoothElements
      (m := n) (n := n') (fun f g => hc' f g) Z
    have hM' : IsZero ((valuesAt b).obj M') := (IsZero.iff_id_eq_zero _).2
      ((h₂' _).1 ((isZero_crystalsAt _).eq_of_src _ _))
    obtain ⟨f, hf⟩ := (h₁ M').2 ε'
    obtain ⟨g, hg⟩ := (h₁' M).2 ε
    dsimp only at hf hg
    refine hM'.of_iso ((valuesAt b).mapIso ⟨g, f, (h₁ M).1 ?_, (h₁' M').1 ?_⟩)
    · simp only [Functor.map_comp, assoc, hf, hg, CategoryTheory.Functor.map_id, id_comp]
    · simp only [Functor.map_comp, assoc, hg, hf, CategoryTheory.Functor.map_id, id_comp]

end SatakeTheory.MainEquivalence

end
