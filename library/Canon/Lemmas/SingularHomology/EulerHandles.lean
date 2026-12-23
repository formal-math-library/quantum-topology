/-
The Euler characteristic of a space with handles attached to a closed subset.
-/
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The Euler characteristic of a space with handles attached

Let a compact Hausdorff space be the union of a closed set `A` and of finitely many disjoint
handles `D² × K` that meet `A` exactly in `S¹ × K`.  Off the cores `{0} × K` the space retracts
onto `A`, so by Mayer–Vietoris `χ(X) = χ(A) + m χ(K)` for `m` handles, and `X` has homology of
finite type if and only if `A` has.

## Main results

* `AlgebraicTopology.IsHomologyFinite.left_of_cover`: finite type of a piece of a cover, from the
  finite type of the space and of the intersection of the two pieces.
* `AlgebraicTopology.IsHomologyFinite.fin_prod`: finitely many copies of a space.
* `AlgebraicTopology.exists_open_cover_of_handles`, `AlgebraicTopology.exists_cover_of_handles`:
  the cover.
* `AlgebraicTopology.eulerCharacteristic_of_handles`: the formula.
-/

open CategoryTheory Limits Metric Set Topology
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

open SingularHomology in
/-- If a space and the intersection of two sets whose interiors cover it have homology of finite
type, then so has each of the sets. -/
theorem IsHomologyFinite.left_of_cover {X : Type} [TopologicalSpace X] {N : ℕ} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) (hX : IsHomologyFinite X N)
    (hI : IsHomologyFinite ↥(U ∩ V) N) : IsHomologyFinite U N := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let H : TopCat.{0} → ℕ → ModuleCat.{0} ℤ := fun Y n =>
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).obj Y
  let S := fun n => ShortComplex.mk _ _ (lift_comp_desc_subspaceι R U V n)
  have hex : ∀ n, Function.Exact (S n).f.hom (S n).g.hom := fun n =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mayerVietoris_exact₂ R U V hUV n)
  let p : ∀ n, ↑(H (TopCat.of U) n ⊞ H (TopCat.of V) n) →ₗ[ℤ] H (TopCat.of U) n := fun n =>
    (biprod.fst : H (TopCat.of U) n ⊞ H (TopCat.of V) n ⟶ _).hom
  have hp : ∀ n, Function.Surjective (p n) := fun n =>
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have := hI.1 n
    have := hX.1 n
    have := isNoetherian_of_range_eq_ker _ _ (hex n).linearMap_ker_eq.symm
    exact Module.Finite.of_surjective (p n) (hp n)
  · have := hI.2 n hn
    have := hX.2 n hn
    have h0 : ∀ x : (S n).X₂, x = 0 := fun x => by
      obtain ⟨y, rfl⟩ := (hex n x).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]
    have : Subsingleton ↑(H (TopCat.of U) n ⊞ H (TopCat.of V) n) :=
      ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    exact (hp n).subsingleton

/-- Finitely many copies of a space with homology of finite type. -/
theorem IsHomologyFinite.fin_prod {Y : Type} [TopologicalSpace Y] {N : ℕ}
    (h : IsHomologyFinite Y N) (n : ℕ) :
    IsHomologyFinite (Fin n × Y) (N + n) ∧
      eulerCharacteristic (Fin n × Y) = n * eulerCharacteristic Y := by
  induction n with
  | zero =>
    exact ⟨isHomologyFinite_of_isEmpty.mono (Nat.zero_le _),
      eulerCharacteristic_of_isEmpty.trans (by simp)⟩
  | succ n ih =>
    let f : Fin 1 ⊕ Fin n ≃ₜ Fin (n + 1) :=
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).toHomeomorphOfDiscrete
    let e : Fin (n + 1) × Y ≃ₜ Y ⊕ (Fin n × Y) :=
      ((f.symm.prodCongr (Homeomorph.refl Y)).trans Homeomorph.sumProdDistrib).trans
        ((Homeomorph.uniqueProd (Fin 1) Y).sumCongr (Homeomorph.refl _))
    obtain ⟨h1, h2⟩ := (h.mono (Nat.le_add_right N n)).sum ih.1
    exact ⟨(h1.of_homeomorph e.symm).mono (by omega), by
      rw [eulerCharacteristic_eq_of_homeomorph e, h2, ih.2]; push_cast; ring⟩

/-- The radial push of a point of the disc to the circle. -/
def discRadialPush (s : I) (b : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨((1 - (s : ℝ)) + s / ‖(b : ℂ)‖) • (b : ℂ), by
    have h1 := mem_closedBall_zero_iff.1 b.2
    have hs := s.2
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne (b : ℂ) 0 with h | h
    · simp [h]
    · have hn : 0 < ‖(b : ℂ)‖ := norm_pos_iff.2 h
      rw [norm_smul_of_nonneg (by have := hs.1; have := hs.2; positivity), add_mul,
        div_mul_cancel₀ _ hn.ne']
      nlinarith [hs.1, hs.2]⟩

/-- The push starts at the point. -/
theorem discRadialPush_zero (b : closedBall (0 : ℂ) 1) : discRadialPush 0 b = b :=
  Subtype.ext (by simp [discRadialPush])

/-- The push ends on the circle, keeps the points off the centre and fixes the circle. -/
theorem discRadialPush_spec (s : I) {b : closedBall (0 : ℂ) 1} (hb : (b : ℂ) ≠ 0) :
    (discRadialPush s b : ℂ) ≠ 0 ∧ ‖(discRadialPush 1 b : ℂ)‖ = 1 ∧
      (‖(b : ℂ)‖ = 1 → discRadialPush s b = b) := by
  have hn : 0 < ‖(b : ℂ)‖ := norm_pos_iff.2 hb
  refine ⟨smul_ne_zero ?_ hb, ?_, fun h => Subtype.ext ?_⟩
  · have hs := s.2
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; simpa using hb
    · have := hs.1
      exact (add_pos_of_pos_of_nonneg (by linarith) (by positivity)).ne'
  · simp [discRadialPush, hn.ne']
  · simp [discRadialPush, h]

/-- A compact Hausdorff space made of a closed set `A` and of disjoint handles `D² × K` which meet
it in `S¹ × K` is covered by two open sets, one which retracts onto `A` and the open handles; they
meet in the punctured open handles. -/
theorem exists_open_cover_of_handles {X K : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {m : ℕ} {A : Set X} (hA : IsClosed A)
    (e : Fin m → closedBall (0 : ℂ) 1 × K → X) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i j p q, e i p = e j q → i = j ∧ p = q)
    (hcov : ∀ x, x ∈ A ∨ ∃ i p, e i p = x)
    (hbd : ∀ i p, e i p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv A U) ∧
      Nonempty (Fin m × (ball (0 : ℂ) 1 × K) ≃ₜ V) ∧
      Nonempty (Fin m × ((Circle × K) × Ioo (0 : ℝ) 1) ≃ₜ ↥(U ∩ V)) := by
  classical
  have hemb : ∀ i, IsClosedEmbedding (e i) := fun i =>
    (he i).isClosedEmbedding fun p q h => (hinj i i p q h).2
  set U : Set X := {x | ∀ i k, e i (⟨0, by simp⟩, k) ≠ x}
  set V : Set X := Aᶜ
  have hUo : IsOpen U := by
    have : U = (⋃ i, range fun k : K => e i (⟨0, by simp⟩, k))ᶜ := by
      ext x; simp [U]
    rw [this]
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((he i).comp (continuous_const.prodMk continuous_id))).isClosed).isOpen_compl
  have hAU : A ⊆ U := fun x hx i k h => by
    have := (hbd i _).1 (h ▸ hx)
    simp at this
  have hU0 : ∀ i p, e i p ∈ U → (p.1 : ℂ) ≠ 0 := fun i p h h0 =>
    h i p.2 (congrArg (e i) (Prod.ext (Subtype.ext h0.symm) rfl))
  have hU1 : ∀ i p, (p.1 : ℂ) ≠ 0 → e i p ∈ U := fun i p h j k hjk => by
    obtain ⟨-, rfl⟩ := hinj _ _ _ _ hjk
    exact h rfl
  have hcover : U ∪ V = univ := by
    exact eq_univ_of_forall fun x => (em (x ∈ A)).imp (fun h => hAU h) id
  -- the deformation of `U` onto `A`
  let F : U × I → X := fun q =>
    if h : ∃ ip : Fin m × closedBall (0 : ℂ) 1 × K, e ip.1 ip.2 = q.1 then
      e h.choose.1 (discRadialPush q.2 h.choose.2.1, h.choose.2.2) else q.1
  have hFe : ∀ (i : Fin m) p (q : U × I), e i p = q.1 →
      F q = e i (discRadialPush q.2 p.1, p.2) := fun i p q hq => by
    have h : ∃ ip : Fin m × closedBall (0 : ℂ) 1 × K, e ip.1 ip.2 = q.1 := ⟨(i, p), hq⟩
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ (h.choose_spec.trans hq.symm)
    simp only [F, dif_pos h]
    rw [h1, h2]
  have hFA : ∀ q : U × I, (q.1 : X) ∈ A → F q = q.1 := fun q hq => by
    by_cases h : ∃ i p, e i p = q.1
    · obtain ⟨i, p, hp⟩ := h
      have hp0 : (p.1 : ℂ) ≠ 0 := hU0 i p (hp ▸ q.1.2)
      rw [hFe i p q hp, (discRadialPush_spec q.2 hp0).2.2 ((hbd i p).1 (hp ▸ hq))]
      exact hp
    · simp only [F]
      rw [dif_neg]
      exact fun ⟨ip, hip⟩ => h ⟨ip.1, ip.2, hip⟩
  have hFc : Continuous F := by
    let P : Option (Fin m) → Set (U × I) := fun o =>
      o.elim {q | (q.1 : X) ∈ A} fun i => {q | (q.1 : X) ∈ range (e i)}
    have hPcl : ∀ o, IsClosed (P o) := by
      rintro (_ | i)
      · exact hA.preimage (continuous_subtype_val.comp continuous_fst)
      · exact (hemb i).isClosed_range.preimage (continuous_subtype_val.comp continuous_fst)
    refine (locallyFinite_of_finite P).continuous (eq_univ_of_forall fun q => ?_) hPcl ?_
    · rcases hcov q.1 with h | ⟨i, p, hp⟩
      · exact mem_iUnion.2 ⟨none, h⟩
      · exact mem_iUnion.2 ⟨some i, p, hp⟩
    rintro (_ | i)
    · exact (continuous_subtype_val.comp continuous_fst).continuousOn.congr fun q hq => hFA q hq
    rw [continuousOn_iff_continuous_domRestrict]
    let h := (hemb i).isEmbedding.toHomeomorph
    let r : P (some i) → closedBall (0 : ℂ) 1 × K := fun q => h.symm ⟨q.1.1, q.2⟩
    have hr : ∀ q, e i (r q) = (q.1.1 : X) := fun q =>
      congrArg Subtype.val (h.apply_symm_apply ⟨q.1.1, q.2⟩)
    have hrc : Continuous r := h.symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
    have hr0 : ∀ q, ((r q).1 : ℂ) ≠ 0 := fun q => hU0 i _ ((hr q).symm ▸ q.1.1.2)
    have hb : Continuous fun q : P (some i) => ((r q).1 : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp hrc)
    have hs : Continuous fun q : P (some i) => ((q.1.2 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact ((he i).comp (((((continuous_const.sub hs).add
      (hs.div hb.norm fun q => norm_ne_zero_iff.2 (hr0 q))).smul hb).subtype_mk fun q =>
        (discRadialPush q.1.2 (r q).1).2).prodMk (continuous_snd.comp hrc))).congr
      fun q => (hFe i (r q) q.1 (hr q)).symm
  have hFU : ∀ q, F q ∈ U := fun q => by
    rcases hcov q.1 with h | ⟨i, p, hp⟩
    · rw [hFA q h]; exact q.1.2
    · rw [hFe i p q hp]
      exact hU1 i _ (discRadialPush_spec q.2 (hU0 i p (hp ▸ q.1.2))).1
  have hF0 : ∀ x : U, F (x, 0) = x := fun x => by
    rcases hcov x with h | ⟨i, p, hp⟩
    · exact hFA (x, 0) h
    · rw [hFe i p (x, 0) hp, discRadialPush_zero]; exact hp
  have hF1 : ∀ x : U, F (x, 1) ∈ A := fun x => by
    rcases hcov x with h | ⟨i, p, hp⟩
    · rw [hFA (x, 1) h]; exact h
    · rw [hFe i p (x, 1) hp]
      exact (hbd i _).2 (discRadialPush_spec 1 (hU0 i p (hp ▸ x.2))).2.1
  let eU : ContinuousMap.HomotopyEquiv A U :=
    { toFun := ContinuousMap.inclusion hAU
      invFun := ⟨fun x => ⟨F (x, 1), hF1 x⟩,
        (hFc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
      left_inv := by
        convert ContinuousMap.Homotopic.refl (ContinuousMap.id A)
        ext a
        exact hFA (Set.inclusion hAU a, 1) a.2
      right_inv := ContinuousMap.Homotopic.symm ⟨
        { toFun := fun q => ⟨F (q.2, q.1), hFU _⟩
          continuous_toFun := (hFc.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
          map_zero_left := fun x => Subtype.ext (hF0 x)
          map_one_left := fun x => rfl }⟩ }
  -- the open handles
  let Φ : Fin m × (ball (0 : ℂ) 1 × K) → X := fun q =>
    e q.1 (⟨q.2.1, ball_subset_closedBall q.2.1.2⟩, q.2.2)
  have hΦc : Continuous Φ := continuous_prod_of_discrete_left.2 fun i =>
    (he i).comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  have hΦi : Function.Injective Φ := by
    rintro ⟨i, b, k⟩ ⟨j, b', k'⟩ h
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h2
    exact Prod.ext h1 (Prod.ext (Subtype.ext h2.1) h2.2)
  have hpiece : ∀ i, (e i '' {p | ‖(p.1 : ℂ)‖ < 1}) =
      Aᶜ \ ⋃ j ∈ {j | j ≠ i}, range (e j) := fun i => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun h => hp.ne ((hbd i p).1 h), ?_⟩
      simp only [mem_iUnion, mem_range, not_exists]
      exact fun j hj q hq => hj (hinj _ _ _ _ hq).1
    · rintro ⟨hx, hx'⟩
      obtain ⟨j, p, rfl⟩ := (hcov x).resolve_left hx
      obtain rfl : j = i := by
        by_contra hne
        exact hx' (mem_iUnion₂.2 ⟨j, hne, mem_range_self p⟩)
      exact ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.2) fun h => hx ((hbd j p).2 h), rfl⟩
  have hpo : ∀ i, IsOpen (e i '' {p | ‖(p.1 : ℂ)‖ < 1}) := fun i =>
    hpiece i ▸ hA.isOpen_compl.sdiff
      ((Set.toFinite _).isClosed_biUnion fun j _ => (hemb j).isClosed_range)
  have hΦo : IsOpenMap Φ := by
    intro O hO
    have hO' : Φ '' O = ⋃ i, Φ '' ({i} ×ˢ {q | (i, q) ∈ O}) := by
      rw [← image_iUnion]
      congr 1
      ext ⟨j, q⟩
      simp
    rw [hO']
    refine isOpen_iUnion fun i => ?_
    let incl : ball (0 : ℂ) 1 × K → closedBall (0 : ℂ) 1 × K :=
      fun q => (⟨q.1, ball_subset_closedBall q.1.2⟩, q.2)
    have hincl : IsEmbedding incl :=
      (IsEmbedding.inclusion
        (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))).prodMap IsEmbedding.id
    have hi : IsEmbedding (e i ∘ incl) := (hemb i).isEmbedding.comp hincl
    obtain ⟨G, hG, hGO⟩ := hi.isInducing.isOpen_iff.1 (hO.preimage (Continuous.prodMk_right i))
    have heq : Φ '' ({i} ×ˢ {q | (i, q) ∈ O}) = G ∩ e i '' {p | ‖(p.1 : ℂ)‖ < 1} := by
      ext x
      constructor
      · rintro ⟨⟨j, q⟩, ⟨hj, hq⟩, rfl⟩
        obtain rfl : j = i := hj
        exact ⟨hGO.ge hq, incl q, mem_ball_zero_iff.1 q.1.2, rfl⟩
      · rintro ⟨hG', p, hp, rfl⟩
        exact ⟨(i, ⟨p.1, mem_ball_zero_iff.2 hp⟩, p.2),
          ⟨rfl, hGO.subset (show ((⟨p.1, mem_ball_zero_iff.2 hp⟩, p.2) : ball (0 : ℂ) 1 × K) ∈
            e i ∘ incl ⁻¹' G from hG')⟩, rfl⟩
    rw [heq]
    exact hG.inter (hpo i)
  have hΦ : IsEmbedding Φ :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hΦc hΦi hΦo).isEmbedding
  have hrange : range Φ = V := by
    ext x
    constructor
    · rintro ⟨⟨i, b, k⟩, rfl⟩ h
      exact (mem_ball_zero_iff.1 b.2).ne ((hbd i _).1 h)
    · intro hx
      obtain ⟨i, p, rfl⟩ := (hcov x).resolve_left hx
      exact ⟨(i, ⟨p.1, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.2)
        fun h => hx ((hbd i p).2 h))⟩, p.2), rfl⟩
  let eV : Fin m × (ball (0 : ℂ) 1 × K) ≃ₜ V :=
    hΦ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  -- the punctured open handles
  let P : Set (ball (0 : ℂ) 1) := {b | (b : ℂ) ≠ 0}
  let Ψ : Fin m × (P × K) → X := fun q => Φ (q.1, q.2.1.1, q.2.2)
  have hΨ : IsEmbedding Ψ :=
    hΦ.comp (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
  have hrangeΨ : range Ψ = U ∩ V := by
    ext x
    constructor
    · rintro ⟨⟨i, b, k⟩, rfl⟩
      exact ⟨hU1 i _ b.2, hrange.subset (mem_range_self _)⟩
    · rintro ⟨hxU, hxV⟩
      obtain ⟨⟨i, b, k⟩, rfl⟩ := hrange.ge hxV
      exact ⟨(i, ⟨b, hU0 i _ hxU⟩, k), rfl⟩
  let eI : Fin m × (P × K) ≃ₜ ↥(U ∩ V) := hΨ.toHomeomorph.trans (Homeomorph.setCongr hrangeΨ)
  let eP : P ≃ₜ Circle × Ioo (0 : ℝ) 1 :=
    { toFun := fun b => (⟨((‖(b.1 : ℂ)‖ : ℝ) : ℂ)⁻¹ * (b.1 : ℂ),
          mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 b.2])⟩,
        ⟨‖(b.1 : ℂ)‖, norm_pos_iff.2 b.2, mem_ball_zero_iff.1 b.1.2⟩)
      invFun := fun q => ⟨⟨((q.2 : ℝ) : ℂ) * (q.1 : ℂ), mem_ball_zero_iff.2 (by
          simp [abs_of_pos q.2.2.1, q.2.2.2, Circle.norm_coe])⟩,
        mul_ne_zero (by exact_mod_cast q.2.2.1.ne') (Circle.coe_ne_zero q.1)⟩
      left_inv := fun b => Subtype.ext (Subtype.ext (by
        have := norm_ne_zero_iff.2 b.2
        simp [this]))
      right_inv := fun q => by
        have h : ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ = (q.2 : ℝ) := by
           simp [abs_of_pos q.2.2.1, Circle.norm_coe]
        have h0 : ((q.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q.2.2.1.ne'
        exact Prod.ext (Subtype.ext (by simp only [h]; exact inv_mul_cancel_left₀ h0 _))
           (Subtype.ext h)
      continuous_toFun := by
        have hb : Continuous fun b : P => (b.1 : ℂ) :=
          continuous_subtype_val.comp continuous_subtype_val
        exact ((((Complex.continuous_ofReal.comp hb.norm).inv₀ fun b =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 b.2)).mul hb).subtype_mk _).prodMk
          (hb.norm.subtype_mk _)
      continuous_invFun := ((((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk
        _) }
  let eQ : P × K ≃ₜ (Circle × K) × Ioo (0 : ℝ) 1 :=
    ((eP.prodCongr (Homeomorph.refl K)).trans (Homeomorph.prodAssoc _ _ _)).trans
      (((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm _ K)).trans
        (Homeomorph.prodAssoc _ _ _).symm)
  exact ⟨U, V, hUo, hA.isOpen_compl, hcover, ⟨eU⟩, ⟨eV⟩,
    ⟨((Homeomorph.refl (Fin m)).prodCongr eQ.symm).trans eI⟩⟩

/-- The same cover, stated by interiors. -/
theorem exists_cover_of_handles {X K : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {m : ℕ} {A : Set X} (hA : IsClosed A)
    (e : Fin m → closedBall (0 : ℂ) 1 × K → X) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i j p q, e i p = e j q → i = j ∧ p = q)
    (hcov : ∀ x, x ∈ A ∨ ∃ i p, e i p = x)
    (hbd : ∀ i p, e i p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1) :
    ∃ U V : Set X, interior U ∪ interior V = Set.univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv A U) ∧
      Nonempty (Fin m × (ball (0 : ℂ) 1 × K) ≃ₜ V) ∧
      Nonempty (Fin m × ((Circle × K) × Ioo (0 : ℝ) 1) ≃ₜ ↥(U ∩ V)) := by
  obtain ⟨U, V, hU, hV, hUV, h⟩ := exists_open_cover_of_handles hA e he hinj hcov hbd
  exact ⟨U, V, by rw [hU.interior_eq, hV.interior_eq, hUV], h⟩

/-- **The Euler characteristic of a space with handles.**  A compact Hausdorff space is the
union of a closed set `A` and of disjoint handles `e i : D² × K → X`, finitely many, that meet
`A` exactly in `S¹ × K`, and the homology of `K` is of finite type.  Then that of `X` is of
finite type if and only if that of `A` is, and then `χ(X) = χ(A) + m χ(K)`. -/
theorem eulerCharacteristic_of_handles {X K : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace K] [CompactSpace K] {m : ℕ} {A : Set X} (hA : IsClosed A)
    (e : Fin m → closedBall (0 : ℂ) 1 × K → X) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i j p q, e i p = e j q → i = j ∧ p = q)
    (hcov : ∀ x, x ∈ A ∨ ∃ i p, e i p = x)
    (hbd : ∀ i p, e i p ∈ A ↔ ‖(p.1 : ℂ)‖ = 1) {N : ℕ} (hK : IsHomologyFinite K N) :
    ((∃ M, IsHomologyFinite A M) ↔ ∃ M, IsHomologyFinite X M) ∧
      ((∃ M, IsHomologyFinite A M) →
        eulerCharacteristic X = eulerCharacteristic A + m * eulerCharacteristic K) := by
  obtain ⟨U, V, hcover, ⟨eU⟩, ⟨eV⟩, ⟨eI⟩⟩ := exists_cover_of_handles hA e he hinj hcov hbd
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨hcK, hcK0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hK
  obtain ⟨hP1, hP2⟩ := hcK.prod_of_contractibleSpace (Y := Ioo (0 : ℝ) 1)
  obtain ⟨hI1, hI2⟩ := hP1.fin_prod m
  obtain ⟨hB1, hB2⟩ := hK.prod_of_contractibleSpace (Y := ball (0 : ℂ) 1)
  obtain ⟨hV1, hV2⟩ := (hB1.of_homeomorph (Homeomorph.prodComm K (ball (0 : ℂ) 1))).fin_prod m
  have hfV := hV1.of_homeomorph eV
  have hfI := hI1.of_homeomorph eI
  refine ⟨⟨fun ⟨M, hM⟩ => ?_, fun ⟨M, hM⟩ => ?_⟩, fun ⟨M, hM⟩ => ?_⟩
  · exact ⟨_, (IsHomologyFinite.of_cover U V hcover
      ((hM.of_homotopyEquiv eU.symm).mono (le_max_left _ ((N + 2) + m)))
      (hfV.mono (le_trans (by omega) (le_max_right _ _))) (hfI.mono (le_max_right _ _))).1⟩
  · exact ⟨_, (IsHomologyFinite.left_of_cover hcover (hM.mono (le_max_left _ ((N + 2) + m)))
      (hfI.mono (le_max_right _ _))).of_homotopyEquiv eU⟩
  · rw [(IsHomologyFinite.of_cover U V hcover
      ((hM.of_homotopyEquiv eU.symm).mono (le_max_left _ ((N + 2) + m)))
      (hfV.mono (le_trans (by omega) (le_max_right _ _))) (hfI.mono (le_max_right _ _))).2,
      ← eulerCharacteristic_eq_of_homotopyEquiv eU, ← eulerCharacteristic_eq_of_homeomorph eV,
      ← eulerCharacteristic_eq_of_homeomorph eI, hI2, hV2, hP2, hcK0,
      eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodComm (ball (0 : ℂ) 1) K), hB2]
    ring

end AlgebraicTopology

end
