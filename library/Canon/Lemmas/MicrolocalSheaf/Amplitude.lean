/-
Germs at compact sets of euclidean spaces vanish in degrees above the amplitude plus the dimension.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.ProperSupport
import Mathlib.Topology.UnitInterval

/-!
# Amplitude of germs at compact sets

If the classes of degree above `b` of a cohomological system vanish near every point of a compact
set that a map embeds in `ℝⁿ`, those of degree above `b + n` vanish near the whole set. For a
direct image along a map that is proper on the support and has such fibres there, the stalks
vanish in degrees above `b + n`.

## Main results

* `TopCat.CohomologicalSystem.vanishesNear_of_injOn`.
* `TopCat.Sheaf.Microlocal.exactAt_stalk_pushforward_of_injOn`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set

noncomputable section

namespace TopCat.CohomologicalSystem

variable {X : Type u} [TopologicalSpace X] [T2Space X] {A : CohomologicalSystem.{w} X}

open Comparison

/-- A class null near two compact sets is null near their union when the classes one degree lower
are null near their intersection. -/
theorem vanishesNear_union_of_inter {i : ℤ} {K₁ K₂ : Set X} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    {W : Opens X} {a : A.H (i + 1) W} (ha₁ : VanishesNear a K₁) (ha₂ : VanishesNear a K₂)
    (hinter : ∀ (V : Opens X), K₁ ∩ K₂ ⊆ V → ∀ e : A.H i V, VanishesNear e (K₁ ∩ K₂)) :
    VanishesNear a (K₁ ∪ K₂) := by
  obtain ⟨V₁, hV₁, hK₁, ha₁⟩ := ha₁
  obtain ⟨V₂, hV₂, hK₂, ha₂⟩ := ha₂
  obtain ⟨e, he⟩ := A.exists_δ_eq i V₁ V₂ (A.res _ (sup_le hV₁ hV₂) a)
    (by rw [A.res_res]; exact ha₁) (by rw [A.res_res]; exact ha₂)
  obtain ⟨O, hO, hKO, heO⟩ := hinter (V₁ ⊓ V₂) (fun x hx => ⟨hK₁ hx.1, hK₂ hx.2⟩) e
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hU⟩ :=
    Opens.exists_le_inf_le_of_isCompact h₁ h₂ hK₁ hK₂ hKO
  refine ⟨U₁ ⊔ U₂, sup_le (hU₁.trans hV₁) (hU₂.trans hV₂),
    union_subset_union hKU₁ hKU₂, ?_⟩
  rw [← A.res_res _ (sup_le_sup hU₁ hU₂) (sup_le hV₁ hV₂), ← he, A.δ_res i hU₁ hU₂,
    show A.res i (inf_le_inf hU₁ hU₂) e = A.res i hU (A.res i hO e) by rw [A.res_res], heO,
    map_zero, map_zero]

/-- **Amplitude.** If classes of degree above `b` vanish near the points of a compact set that
embeds in `ℝⁿ`, classes of degree above `b + n` vanish near the set. -/
theorem vanishesNear_of_injOn {b : ℤ} :
    ∀ (n : ℕ) (π : C(X, Fin n → ℝ)) {K : Set X}, IsCompact K → InjOn π K →
      (∀ x ∈ K, ∀ i, b < i → ∀ (W : Opens X), x ∈ W → ∀ a : A.H i W, VanishesNear a {x}) →
        ∀ i, b + n < i → ∀ (W : Opens X), K ⊆ W → ∀ a : A.H i W, VanishesNear a K := by
  intro n
  induction n with
  | zero =>
    intro π K hK hinj hpt i hi W hW a
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨⊥, bot_le, empty_subset _, A.eq_zero_bot _ _⟩
    · obtain rfl : K = {x} := Subsingleton.eq_singleton_of_mem
        (fun y hy z hz => hinj hy hz (Subsingleton.elim _ _)) hx
      exact hpt x rfl i (by simpa using hi) W (hW rfl) a
  | succ n ih =>
    intro π K hK hinj hpt i hi W hW a
    push_cast at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    let f : X → ℝ := fun x => π x (Fin.last n)
    have hf : Continuous f := (continuous_apply _).comp π.continuous
    let π' : C(X, Fin n → ℝ) := ⟨fun x => Fin.init (π x), by unfold Fin.init; fun_prop⟩
    have hlev : ∀ c, ∀ l, b + n < l → ∀ (V : Opens X), K ∩ f ⁻¹' {c} ⊆ V →
        ∀ e : A.H l V, VanishesNear e (K ∩ f ⁻¹' {c}) := fun c l hl V hV e =>
      ih π' (hK.inter_right (isClosed_singleton.preimage hf))
        (fun x hx y hy hxy => hinj hx.1 hy.1 (by
          refine funext (Fin.lastCases ?_ fun m => congrFun hxy m)
          exact hx.2.trans hy.2.symm))
        (fun x hx => hpt x hx.1) l hl V hV e
    obtain ⟨R, hR⟩ := (hK.image hf).isBounded.subset_closedBall 0
    obtain ⟨p, r, hpr, hKI⟩ : ∃ p r : ℝ, p ≤ r ∧ ∀ x ∈ K, f x ∈ Icc p r := by
      refine ⟨-|R|, |R|, by linarith [abs_nonneg R], fun x hx => ?_⟩
      have := hR ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      exact ⟨by linarith [neg_abs_le (f x), le_abs_self R],
        by linarith [le_abs_self (f x), le_abs_self R]⟩
    have hloc : ∀ c : ℝ, ∃ I : Set ℝ, IsOpen I ∧ c ∈ I ∧ ∃ (V : Opens X) (h : V ≤ W),
        K ∩ f ⁻¹' I ⊆ V ∧ A.res _ h a = 0 := by
      intro c
      obtain ⟨V, hV, hKV, hVa⟩ := hlev c (j + 1) (by omega) W (fun x hx => hW hx.1) a
      refine ⟨(f '' (K \ V))ᶜ, ((hK.diff V.isOpen).image hf).isClosed.isOpen_compl, ?_, V, hV,
        fun x hx => by_contra fun hxV => hx.2 ⟨x, ⟨hx.1, hxV⟩, rfl⟩, hVa⟩
      rintro ⟨x, hx, hxc⟩
      exact hx.2 (hKV ⟨hx.1, hxc⟩)
    choose I hI hcI N hN hKN hNa using hloc
    obtain ⟨t, ht0, htm, ⟨M, htM⟩, htI⟩ := exists_monotone_Icc_subset_open_cover_Icc hpr
      (c := fun c : Icc p r => Subtype.val ⁻¹' I c)
      (fun c => (hI c).preimage continuous_subtype_val)
      (fun c _ => mem_iUnion.2 ⟨c, hcI c⟩)
    have hfin : ∀ m, VanishesNear a (K ∩ f ⁻¹' Icc p (t m : ℝ)) := by
      intro m
      induction m with
      | zero =>
        rw [ht0, Icc_self]
        exact hlev p (j + 1) (by omega) W (fun x hx => hW hx.1) a
      | succ m ihm =>
        obtain ⟨c, hc⟩ := htI m
        have hmid : VanishesNear a (K ∩ f ⁻¹' Icc (t m : ℝ) (t (m + 1))) :=
          ⟨N c, hN c, fun x hx => hKN c ⟨hx.1, hc (a := ⟨f x, (t m).2.1.trans hx.2.1,
            hx.2.2.trans (t (m + 1)).2.2⟩) hx.2⟩, hNa c⟩
        have e₁ : K ∩ f ⁻¹' Icc p (t (m + 1) : ℝ) = (K ∩ f ⁻¹' Icc p (t m : ℝ)) ∪
            (K ∩ f ⁻¹' Icc (t m : ℝ) (t (m + 1))) := by
          rw [← inter_union_distrib_left, ← preimage_union,
            Icc_union_Icc_eq_Icc (t m).2.1 (htm m.le_succ)]
        have e₂ : (K ∩ f ⁻¹' Icc p (t m : ℝ)) ∩ (K ∩ f ⁻¹' Icc (t m : ℝ) (t (m + 1))) =
            K ∩ f ⁻¹' {(t m : ℝ)} := by
          rw [← inter_inter_distrib_left, ← preimage_inter,
            Icc_inter_Icc_eq_singleton (t m).2.1 (htm m.le_succ)]
        rw [e₁]
        refine vanishesNear_union_of_inter (hK.inter_right (isClosed_Icc.preimage hf))
          (hK.inter_right (isClosed_Icc.preimage hf)) ihm hmid ?_
        rw [e₂]
        exact fun V hV e => hlev _ j (by omega) V hV e
    obtain ⟨V, hV, hKV, hVa⟩ := hfin M
    rw [htM M le_rfl] at hKV
    exact ⟨V, hV, fun x hx => hKV ⟨hx, hKI x hx⟩, hVa⟩

end TopCat.CohomologicalSystem

namespace TopCat.Sheaf.Microlocal

open CohomologicalSystem SheafComplex

variable {R : Type u} [Ring R] {Z Y : TopCat.{u}} [T2Space Z] {q : Z ⟶ Y}
  {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ} {S : Set Z}

/-- The stalk at `y` of a direct image vanishes above `b + n` if those of the complex vanish above
`b`, the map is closed on the support and the trace of the fibre there embeds in `ℝⁿ`. -/
theorem exactAt_stalk_pushforward_of_injOn (hflJ : ∀ i, (J.X i).IsFlasque) {m₀ : ℤ}
    (hbJ : ∀ i < m₀, IsZero (J.X i)) (hS : IsClosed S) (hq : IsClosedMap (S.domRestrict q))
    (hoff : ∀ z ∉ S, ∀ k,
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt k)
    {b : ℤ} (hb : ∀ z ∈ S, ∀ k, b < k →
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt k)
    {y : Y} (hfib : IsCompact (q ⁻¹' {y} ∩ S)) {n : ℕ} (π : C(Z, Fin n → ℝ))
    (hπ : InjOn π (q ⁻¹' {y} ∩ S)) {k : ℤ} (hk : b + n < k) :
    (((moduleStalk R y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J)).ExactAt k := by
  refine (exactAt_stalk_iff y k).2 fun V hyV c hc => ?_
  let c' : cocycles J k (Opens.comap q.hom (V ⊓ ⊤)) := ⟨c, hc.1⟩
  have hpt : ∀ z ∈ q ⁻¹' {y} ∩ S, ∀ i, b < i → ∀ (W : Opens Z), z ∈ W →
      ∀ a : (sectionsSystem J hflJ hbJ).H i W,
        Comparison.VanishesNear a {z} := by
    intro z hz i hi W hzW a
    obtain ⟨d, rfl⟩ := cohomologyClass_surjective J a
    obtain ⟨W', hW', hzW', e, -, he⟩ := (exactAt_stalk_iff z i).1 (hb z hz.2 i hi) W hzW
      (SheafComplex.res J inf_le_left d.1) ⟨(cocyclesRes J inf_le_left d).2, isRel_bot _⟩
    rw [SheafComplex.res_res] at he
    refine ⟨W' ⊓ ⊤, inf_le_left.trans hW', singleton_subset_iff.2 ⟨hzW', True.intro⟩, ?_⟩
    exact (cohomologyClass_eq_zero_iff J (cocyclesRes J _ d)).2 ⟨e, isRel_bot _, he⟩
  obtain ⟨O, hO, hKO, hOa⟩ := vanishesNear_of_injOn n π hfib hπ hpt k hk
    (Opens.comap q.hom (V ⊓ ⊤)) (fun z hz => ⟨by
      show q z ∈ V
      rw [hz.1]
      exact hyV, True.intro⟩) (cohomologyClass J c')
  obtain ⟨V', hyV', hV'⟩ := exists_opens_preimage_inter_subset hq O.isOpen (y := y) hKO
  let T : Opens Z := Opens.comap q.hom (V' ⊓ V ⊓ ⊤)
  have hT : T ≤ Opens.comap q.hom (V ⊓ ⊤) := fun z hz => ⟨hz.1.2, True.intro⟩
  have hzero := (vanishesOff_sectionsSystem hflJ hbJ hoff).eq_zero hS
    (inf_le_right : O ⊓ T ≤ T) (fun z hz => ⟨hV' ⟨hz.1.1.1, hz.2⟩, hz.1⟩)
    (a := (sectionsSystem J hflJ hbJ).res k hT (cohomologyClass J c')) (by
      refine ((sectionsSystem J hflJ hbJ).res_res k _ hT _).trans
        (Eq.trans ((sectionsSystem J hflJ hbJ).res_res k
          (inf_le_left : O ⊓ T ≤ O) hO _).symm ?_)
      rw [hOa, map_zero])
  obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff J (cocyclesRes J hT c')).1 hzero
  exact ⟨V' ⊓ V, inf_le_right, ⟨hyV', hyV⟩, e, isRel_bot _, he⟩

end TopCat.Sheaf.Microlocal
