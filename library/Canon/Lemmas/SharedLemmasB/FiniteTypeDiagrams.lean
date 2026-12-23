/-
Vassiliev invariants of knots on singular knots and on diagrams with switched crossings.
-/
import Canon.Lemmas.SharedLemmasB.PlaneDiagramProjection
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Vassiliev.SingularOfCrossings
import Canon.Vassiliev.Symbol

/-!
# Vassiliev invariants on singular knots and on diagrams

`Vassiliev.invariantsOfOrderLE` tests an invariant of knots on the resolutions of singular knots,
and `Khovanov.PlaneDiagram.IsFiniteType` tests a function of knot diagrams on the ways of switching
some of their crossings.  For an isotopy invariant of knots, read on the knots that the diagrams
draw, the two conditions are the same: any crossings of a diagram are the double points of a
singular knot, and every singular knot has a resolution whose knots are drawn over one plane curve.

## Main results

* `SharedLemmasB.mem_invariantsOfOrderLE_iff_isFiniteType`
-/

open Real (pi)
open Diagram (SameParam)
open scoped Manifold

namespace SharedLemmasB

open Khovanov PlaneDiagram Vassiliev

/-- The alternating sum over the sets of points of an injective family, the vertex of a set being
false at its points, is the alternating sum over the face of the cube. -/
theorem sum_powerset_image_eq_faceSum {κ α A : Type*} [DecidableEq κ] [DecidableEq α]
    [AddCommGroup A] {x : κ → α} (hx : Function.Injective x) (f : (κ → Bool) → A) (s : Finset κ)
    (ε : κ → Bool) :
    ∑ σ ∈ (s.image x).powerset, (-1 : ℤ) ^ σ.card •
      f (Cube.vertex s (s.filter fun j => x j ∉ σ) ε) = Cube.faceSum f s ε := by
  unfold Cube.faceSum
  refine Finset.sum_bij' (fun σ _ => s.filter fun j => x j ∉ σ) (fun t _ => (s \ t).image x)
    (fun σ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))
    (fun t _ => Finset.mem_powerset.2 (Finset.image_subset_image Finset.sdiff_subset)) ?_ ?_ ?_
  · intro σ hσ
    have hσ' := Finset.mem_powerset.1 hσ
    ext y
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
    constructor
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      exact h hj
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hσ' hy)
      exact ⟨j, ⟨hj, fun _ => hy⟩, rfl⟩
  · intro t ht
    have ht' := Finset.mem_powerset.1 ht
    ext j
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, not_exists, not_and]
    exact ⟨fun h => by_contra fun hj => h.2 j ⟨h.1, hj⟩ rfl,
      fun hj => ⟨ht' hj, fun l hl hlj => hl.2 (hx hlj ▸ hj)⟩⟩
  · intro σ hσ
    have hσ' := Finset.mem_powerset.1 hσ
    have h1 : (s.filter fun j => x j ∈ σ).image x = σ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨-, h⟩, rfl⟩
        exact h
      · intro hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hσ' hy)
        exact ⟨j, ⟨hj, hy⟩, rfl⟩
    have h2 : σ.card = s.card - (s.filter fun j => x j ∉ σ).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := s) fun j => x j ∈ σ, Nat.add_sub_cancel,
        ← Finset.card_image_of_injective _ hx, h1]
    rw [h2]

/-- The parameters of the crossings of a diagram with one component lie, up to the period, in a
finite set. -/
theorem exists_finset_crossingParams (P : Diagram.PlaneDiagram 1) :
    ∃ F : Finset ℝ, ∀ s t, P 0 s = P 0 t → ¬ SamePt s t → ∃ x ∈ F, SamePt s x := by
  refine ⟨(P.finite_crossingParams.image Prod.snd).toFinset, fun s t hst hne => ?_⟩
  have hp : (0 : ℝ) < 2 * pi := by positivity
  have hs : SamePt s (toIcoMod hp 0 s) :=
    ⟨toIcoDiv hp 0 s, by rw [self_sub_toIcoMod, zsmul_eq_mul]⟩
  refine ⟨toIcoMod hp 0 s, ?_, hs⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨(0, toIcoMod hp 0 s), ⟨?_, 0, t, ?_, fun h => hne (hs.trans h.2)⟩, rfl⟩
  · simpa using toIcoMod_mem_Ico hp 0 s
  · rw [← hst]
    exact (hs.apply_eq (P.periodic 0)).symm

variable {A : Type*} [AddCommGroup A] {d : ℕ}
  {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
  {ν : PlaneDiagram → A}

/-- A Vassiliev invariant of order at most `d`, read on the knots of plane diagrams, is of finite
type of degree at most `d`. -/
theorem isFiniteType_of_isVassilievOfOrderLE (hv : Knot.Link.IsVassilievOfOrderLE d v)
    (hν : ∀ (D : PlaneDiagram) (i : Fin D.n), D.n = 1 → ν D = v (D.spaceKnot i)) :
    IsFiniteType ν d := by
  classical
  have hiso : ∀ D D' : PlaneDiagram, D.n = 1 → D.IsotopicIn Set.univ D' → ν D = ν D' := by
    intro D D' hn h
    have hn' : D'.n = 1 := h.n_eq ▸ hn
    rw [hν D ⟨0, hn ▸ one_pos⟩ hn, hν D' ⟨0, hn' ▸ one_pos⟩ hn']
    exact hv.1 _ _ (isotopicB_spaceKnot_of_isotopicIn h hn' _ _)
  refine ⟨fun D D' hn h => hiso D D' hn h.isotopicIn_univ, fun D D' hn h => ?_,
    fun D S E hn hS hcard hE => ?_⟩
  · rcases h.isotopicIn_univ with h' | h'
    · exact hiso D D' hn h'
    · exact (hiso D' D (h'.n_eq.trans hn) h').symm
  have : Subsingleton (Fin D.n) := by rw [hn]; infer_instance
  let i : Fin D.n := ⟨0, hn ▸ one_pos⟩
  obtain ⟨P, hP⟩ := D.exists_isProjectionOf_spaceKnot i
  have hpi : 2 * pi ≠ 0 := by positivity
  -- the chosen crossings and their parameters
  let x : Fin (d + 1) → ℝ × ℝ := fun j => ((S.equivFinOfCardEq hcard).symm j : ℝ × ℝ)
  have hx : Function.Injective x := Subtype.val_injective.comp (Equiv.injective _)
  have hxS : Finset.univ.image x = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Subtype.coe_prop _, fun hy =>
      ⟨S.equivFinOfCardEq hcard ⟨y, hy⟩, by rw [Equiv.symm_apply_apply]⟩⟩
  have hcr : ∀ j, ∃ a b : ℝ, P 0 a = planePoint (x j) ∧ P 0 b = planePoint (x j) ∧
      ¬ SamePt a b ∧ P.IsOver 0 a := by
    intro j
    obtain ⟨i₁, i₂, s, t, hs, ht, hne⟩ := hS (Subtype.coe_prop ((S.equivFinOfCardEq hcard).symm j))
    rw [Subsingleton.elim i₁ i, Subsingleton.elim i₂ i] at *
    have hPs : ∀ r, P 0 (2 * pi * r) = planePoint (D.toFun i r).1 := fun r => by
      rw [hP.1, vertProj_spaceKnot, mul_div_cancel_left₀ _ hpi]
    have hne' : ¬ SameParam (0 : Fin 1) (0 : Fin 1) (2 * pi * s) (2 * pi * t) := fun h => hne (by
      simpa only [mul_div_cancel_left₀ _ hpi] using (D.sameParam_iff_toFun_eq i 0 0 _ _).1 h)
    have hst : P 0 (2 * pi * s) = P 0 (2 * pi * t) := by rw [hPs, hPs, hs, ht]
    by_cases ho : P.IsOver 0 (2 * pi * s)
    · exact ⟨_, _, by rw [hPs, hs], by rw [hPs, ht], fun h => hne' ⟨rfl, h⟩, ho⟩
    · exact ⟨_, _, by rw [hPs, ht], by rw [hPs, hs], fun h => hne' ⟨rfl, h.symm⟩,
        by_contra fun h => ho ((P.isOver_xor hst hne').2 h)⟩
  choose a b ha hb hab ho using hcr
  obtain ⟨F, hF⟩ := exists_finset_crossingParams P
  obtain ⟨K, T, D', hT, hdiag, hfun, hover, hrest⟩ := exists_singularLink_planeDiagram hP a b
    (fun j => ⟨(ha j).trans (hb j).symm, hab j⟩)
    (fun j j' h => hx (planePoint.injective ((ha j).symm.trans (h.trans (ha j'))))) F hF
  have key : ∀ σ ∈ S.powerset, ν (E σ) = v (T (Cube.vertex Finset.univ
      (Finset.univ.filter fun j => x j ∉ σ) fun _ => true)) := by
    intro σ hσ
    set ε := Cube.vertex Finset.univ (Finset.univ.filter fun j => x j ∉ σ) fun _ => true with hε
    have hεj : ∀ j, ε j = true ↔ x j ∉ σ := fun j => by simp [hε, Cube.vertex]
    have hsw := hE σ hσ
    have hn' : (E σ).n = 1 := by
      obtain ⟨h, -⟩ := hsw
      exact h.symm.trans hn
    obtain ⟨P', hP'⟩ := (E σ).exists_isProjectionOf_spaceKnot ⟨0, hn' ▸ one_pos⟩
    obtain ⟨h1, h2⟩ := (isSwitchAt_iff hn hn' i _ hP hP' σ).1 hsw
    have hPP : D' ε = P' := by
      refine Diagram.PlaneDiagram.ext (fun k t => ?_) fun k s => ?_
      · rw [Subsingleton.elim k 0, hfun, h1]
      rw [Subsingleton.elim k 0]
      by_cases hc : ∃ t, P 0 s = P 0 t ∧ ¬ SameParam (0 : Fin 1) (0 : Fin 1) s t
      · obtain ⟨t, hst, hne⟩ := hc
        rw [h2 s t hst hne]
        by_cases hj : ∃ j, P 0 s = P 0 (a j)
        · obtain ⟨j, hj⟩ := hj
          have hbj : ¬ P.IsOver 0 (b j) := fun h => (P.isOver_xor ((ha j).trans (hb j).symm)
            fun h' => hab j h'.2).1 (ho j) h
          have hbD : (D' ε).IsOver 0 (b j) ↔ ¬ (D' ε).IsOver 0 (a j) :=
            (D' ε).isOver_xor (by rw [hfun, hfun, ha, hb]) fun h' => hab j h'.symm.2
          rw [hj, ha, planePoint.symm_apply_apply, Finset.mem_coe, ← hεj, ← hover]
          rcases P.no_triple hj ((ha j).trans (hb j).symm) with h3 | h3 | h3
          · rw [(D' ε).over_iff_of_sameParam h3, P.over_iff_of_sameParam h3]
            exact (iff_true_left (ho j)).symm
          · exact absurd h3.2 (hab j)
          · rw [(D' ε).over_iff_of_sameParam h3, P.over_iff_of_sameParam h3, hbD]
            exact (iff_false_left hbj).symm
        · rw [hrest ε s fun j h => hj ⟨j, h⟩]
          refine (iff_true_right fun hmem => hj ?_).symm
          have h3 := Finset.mem_powerset.1 hσ hmem
          rw [← hxS, Finset.mem_image] at h3
          obtain ⟨j, -, h4⟩ := h3
          exact ⟨j, by rw [ha, h4, planePoint.apply_symm_apply]⟩
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · obtain ⟨k, t, h3, h4⟩ := (D' ε).isOver_crossing h
          rw [Subsingleton.elim k 0] at h3 h4
          exact hc ⟨t, by rw [← hfun ε, ← hfun ε, h3], h4⟩
        · obtain ⟨k, t, h3, h4⟩ := P'.isOver_crossing h
          rw [Subsingleton.elim k 0] at h3 h4
          exact hc ⟨t, by rw [← h1, ← h1, h3], h4⟩
    obtain ⟨L', hL', hDL⟩ := hdiag ε
    rw [hν _ _ hn', hv.1 _ _ hL']
    exact (hv.1 _ _ (hDL.isotopic (hPP ▸ hP'))).symm
  rw [Finset.sum_congr rfl fun σ hσ => by rw [key σ hσ], ← hxS,
    sum_powerset_image_eq_faceSum hx (fun ε => v (T ε)), Cube.faceSum_univ]
  exact hv.2 (d + 1) K T d.lt_succ_self hT

/-- An isotopy invariant of knots that is of finite type of degree at most `d` on the knots of plane
diagrams is a Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_of_isFiniteType (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (hν : ∀ (D : PlaneDiagram) (i : Fin D.n), D.n = 1 → ν D = v (D.spaceKnot i))
    (h : IsFiniteType ν d) : Knot.Link.IsVassilievOfOrderLE d v := by
  classical
  refine ⟨hv, fun k K T' hk hT' => ?_⟩
  obtain ⟨T, P, p, q, hT, hdiag, hfun, hpq, hinj, hover, hrest⟩ := exists_resolution_planeDiagram K
  refine sum_resolution_eq_zero_of_sum_resolution_eq_zero K hT hT' v hv ?_
  have hpi : 2 * pi ≠ 0 := by positivity
  -- the diagrams of the knots of the resolution
  have hE : ∀ ε, ∃ E : PlaneDiagram, E.n = 1 ∧ v (T ε) = ν E ∧
      ∀ i, (P ε).IsProjectionOf (E.spaceKnot i) := fun ε => by
    obtain ⟨L, hL, hPL⟩ := hdiag ε
    obtain ⟨E, hn, hE⟩ := exists_spaceKnot_eq hPL
    exact ⟨E, hn, by rw [hν E ⟨0, hn ▸ one_pos⟩ hn, hE, hv _ _ hL], fun i => by rwa [hE]⟩
  choose E hn hvE hPE using hE
  set P₀ : Diagram.PlaneDiagram 1 := P fun _ => false with hP₀
  let x : Fin k → ℝ × ℝ := fun j => planePoint.symm (P₀ 0 (p j))
  have hx : Function.Injective x := fun j j' hj => hinj j j' (planePoint.symm.injective hj)
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (Finset.univ : Finset (Fin k)).card by rw [Finset.card_fin]; omega)
  have h1 : ∀ ε, Cube.faceSum (fun ε => v (T ε)) s ε = 0 := fun ε => by
    rw [← sum_powerset_image_eq_faceSum hx]
    refine (Finset.sum_congr rfl fun σ _ => by rw [hvE]).trans
      (h.2.2 (E (Cube.vertex s s ε)) (s.image x)
        (fun σ => E (Cube.vertex s (s.filter fun j => x j ∉ σ) ε)) (hn _) ?_ ?_ fun σ hσ => ?_)
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      set η := Cube.vertex s s ε with hη
      have hPs : ∀ (i : Fin (E η).n) t, ((E η).toFun i (t / (2 * pi))).1 =
          planePoint.symm (P₀ 0 t) := fun i t => by
        rw [← hfun η, (hPE η i).1, vertProj_spaceKnot, planePoint.symm_apply_apply]
      refine ⟨⟨0, (hn η) ▸ one_pos⟩, ⟨0, (hn η) ▸ one_pos⟩, p j / (2 * pi), q j / (2 * pi), hPs _ _,
        by rw [hPs, ← (hpq j).1], fun h => (hpq j).2 (((E η).sameParam_iff_toFun_eq _ 0 0 _ _).2 h)⟩
    · rw [Finset.card_image_of_injective _ hx, hs]
    · set η := Cube.vertex s s ε with hη
      set η' := Cube.vertex s (s.filter fun j => x j ∉ σ) ε with hη'
      have hηj : ∀ j, η' j = true ↔ (η j = true ↔ x j ∉ σ) := fun j => by
        by_cases hj : j ∈ s
        · simp [hη, hη', Cube.vertex, hj]
        · have hxj : x j ∉ σ := fun hmem => by
            obtain ⟨l, hl, hlj⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hσ hmem)
            exact hj (hx hlj ▸ hl)
          simp [hη, hη', Cube.vertex, hj, hxj]
      refine (isSwitchAt_iff (hn _) (hn _) ⟨0, (hn _) ▸ one_pos⟩ ⟨0, (hn _) ▸ one_pos⟩ (hPE _ _)
        (hPE _ _) _).2 ⟨fun t => by rw [hfun, hfun η], fun a b hab hne => ?_⟩
      rw [hfun η] at hab ⊢
      rw [hfun η] at hab
      by_cases hj : ∃ j, P₀ 0 a = P₀ 0 (p j)
      · obtain ⟨j, hj⟩ := hj
        have hq : ∀ ζ, (P ζ).IsOver 0 (q j) ↔ ¬ (P ζ).IsOver 0 (p j) := fun ζ =>
          (P ζ).isOver_xor (by rw [hfun ζ, hfun ζ]; exact (hpq j).1.symm)
            fun h' => (hpq j).2 h'.symm
        have hxj : planePoint.symm (P₀ 0 a) ∉ (σ : Set (ℝ × ℝ)) ↔ x j ∉ σ := by
          rw [hj, Finset.mem_coe]
        rw [hxj]
        rcases P₀.no_triple hj (hpq j).1 with h3 | h3 | h3
        · rw [(P η').over_iff_of_sameParam h3, (P η).over_iff_of_sameParam h3, hover, hover, hηj]
        · exact absurd h3 (hpq j).2
        · rw [(P η').over_iff_of_sameParam h3, (P η).over_iff_of_sameParam h3, hq, hq, hover, hover,
            hηj]
          tauto
      · rw [hrest η' a fun j h => hj ⟨j, h⟩, hrest η a fun j h => hj ⟨j, h⟩]
        refine (iff_true_right fun hmem => hj ?_).symm
        obtain ⟨j, -, h4⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hσ hmem)
        exact ⟨j, (planePoint.symm.injective h4).symm⟩
  have h2 := Cube.faceSum_eq_zero_of_subset (Finset.subset_univ s) h1 fun _ => true
  rwa [Cube.faceSum_univ] at h2

/-- **Vassiliev invariants on singular knots and on diagrams.**  Let `v` be an isotopy invariant of
knots in `ℝ³` with values in a commutative ring and `ν` a function of plane diagrams that takes on a
diagram with one component the value of `v` at its knot.  Then `v` is a Vassiliev invariant of order
at most `d` exactly when `ν` is of finite type of degree at most `d`. -/
theorem mem_invariantsOfOrderLE_iff_isFiniteType {R : Type*} [CommRing R]
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    {ν : PlaneDiagram → R} (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (hν : ∀ (D : PlaneDiagram) (i : Fin D.n), D.n = 1 → ν D = v (D.spaceKnot i)) (d : ℕ) :
    v ∈ invariantsOfOrderLE R 1 d ↔ IsFiniteType ν d :=
  ⟨fun h => isFiniteType_of_isVassilievOfOrderLE h hν,
    isVassilievOfOrderLE_of_isFiniteType hv hν⟩

end SharedLemmasB
