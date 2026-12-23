/-
The cores of two annuli with common sides form a bounding pair.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Surface.BoundingPair
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The curves of a bounding pair

When two disjoint annuli have the connected sets `C` and `D` on their lower and upper sides, the
complement of each core is connected and that of both is not.  An isotopy carrying one curve onto
another carries the conjugacy class of the first to that of the second or of its inverse, so a
homomorphism which kills the first and not the second shows that there is none.

## Main results

* `StableMappingClass.not_isotopicWithCompactSupport_of_hom`: curves told apart by a homomorphism.
* `StableMappingClass.isBoundingPair_of_sides`: the bounding pair.
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A homomorphism which kills a representative of one circle and not one of another shows that
no isotopy carries the one circle onto the other. -/
theorem not_isotopicWithCompactSupport_of_hom {x₀ : S} {G : Type*} [Group G]
    (Ψ : FundamentalGroup S x₀ →* G) {γA γB : C(Circle, S)} (hA : Injective γA)
    (hB : Injective γB) {yA yB : FundamentalGroup S x₀} (hyA : RepresentsLoop yA γA)
    (hyB : RepresentsLoop yB γB) (hΨA : Ψ yA = 1) (hΨB : Ψ yB ≠ 1) :
    ¬ Surface.IsotopicWithCompactSupport (range γA) (range γB) := by
  rintro ⟨h, hc, h0, -, h1⟩
  let L : Circle ≃ₜ ↥(range γB) := (γB.continuous.isClosedEmbedding hB).isEmbedding.toHomeomorph
  have hmem : ∀ z, h 1 (γA z) ∈ range γB := fun z => h1.subset ⟨_, mem_range_self z, rfl⟩
  let u : C(Circle, Circle) := ⟨fun z => L.symm ⟨h 1 (γA z), hmem z⟩, by fun_prop⟩
  have hu : ∀ z, γB (u z) = h 1 (γA z) := fun z =>
    congrArg Subtype.val (L.apply_symm_apply ⟨h 1 (γA z), hmem z⟩)
  have hui : Injective u := fun z z' hz => hA ((h 1).injective (by rw [← hu, ← hu, hz]))
  have hhom : γA.Homotopic (γB.comp u) :=
    ⟨{ toFun := fun p => h p.1 (γA p.2)
       continuous_toFun := hc.comp (continuous_fst.prodMk (γA.continuous.comp continuous_snd))
       map_zero_left := fun z => by rw [h0]; rfl
       map_one_left := fun z => (hu z).symm }⟩
  set d := Circle.degree u
  obtain ⟨q, hq⟩ := hyB
  have hyd : RepresentsLoop (yB ^ d) (γB.comp u) := by
    rw [← representsLoop_mulEquivOfPath_iff q, map_zpow, hq]
    have hz : RepresentsLoop (circleClass (ContinuousMap.id Circle) ^ d) u := by
      rw [Circle.representsLoop_iff, map_zpow]
      exact (congrArg (· ^ d) Circle.fundamentalGroupEquiv_circleClass_id).trans
        (by rw [← ofAdd_zsmul, smul_eq_mul, mul_one])
    have := hz.map γB
    rw [map_zpow] at this
    exact this
  obtain ⟨a, ha⟩ := isConj_iff.1 ((hyA.of_homotopic hhom).isConj hyd)
  have hd : Ψ (yB ^ d) = 1 := by
    rw [← ha, map_mul, map_mul, hΨA, mul_one, ← map_mul, mul_inv_cancel, map_one]
  rcases Circle.degree_eq_one_or_neg_one_of_injective u hui with hd' | hd' <;>
    (rw [show d = _ from hd'] at hd; simp at hd; exact hΨB hd)

omit [T2Space S] in
/-- A connected set stays connected off a closed set with a neighbourhood that is connected off
it. -/
private theorem isPreconnected_compl_of_nhds {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {A U : Set X} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hc : IsPreconnected (U \ A)) : IsPreconnected Aᶜ := by
  intro P Q hP hQ hsub hPne hQne
  by_contra hne
  have hdis : ∀ x, x ∈ Aᶜ → x ∈ P → x ∉ Q := fun x hx hxP hxQ => hne ⟨x, hx, hxP, hxQ⟩
  have key : ∀ P' Q' : Set X, IsOpen P' → IsOpen Q' → Aᶜ ⊆ P' ∪ Q' →
      (∀ x, x ∈ Aᶜ → x ∈ P' → x ∉ Q') → (Aᶜ ∩ Q').Nonempty → (Aᶜ ∩ P').Nonempty →
      U \ A ⊆ P' → False := by
    intro P' Q' hP' hQ' hsub' hdis' ⟨y, hy, hyQ⟩ ⟨z, hz, hzP⟩ hUP
    obtain ⟨w, -, hw, hw'⟩ := PreconnectedSpace.isPreconnected_univ (α := X) (P' ∪ U) (Aᶜ ∩ Q')
      (hP'.union hU) (hA.isOpen_compl.inter hQ')
      (fun x _ => by
        by_cases hx : x ∈ A
        · exact Or.inl (Or.inr (hAU hx))
        · exact (hsub' hx).imp Or.inl fun h => ⟨hx, h⟩)
      ⟨z, mem_univ _, Or.inl hzP⟩ ⟨y, mem_univ _, hy, hyQ⟩
    exact hdis' w hw'.1 (hw.elim id fun h => hUP ⟨h, hw'.1⟩) hw'.2
  have hmix : ∀ x, x ∈ U \ A → x ∈ P ∨ x ∈ Q := fun x hx => hsub hx.2
  rcases hc.subset_or_subset (hA.isOpen_compl.inter hP) (hA.isOpen_compl.inter hQ)
      (disjoint_left.2 fun x hx hx' => hdis x hx.1 hx.2 hx'.2)
      (fun x hx => (hmix x hx).imp (fun h => ⟨hx.2, h⟩) fun h => ⟨hx.2, h⟩) with h | h
  · exact key P Q hP hQ hsub hdis hQne hPne (h.trans inter_subset_right)
  · exact key Q P hQ hP (by rwa [union_comm]) (fun x hx h h' => hdis x hx h' h) hPne hQne
      (h.trans inter_subset_right)

omit [T2Space S] in
/-- A connected side stays connected off the core of a collar. -/
private theorem isPreconnected_sdiff_core {e : Circle × Icc (0 : ℝ) 1 → S} (hc : Continuous e)
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) {C : Set S}
    (hC : IsPreconnected C) {J : Set ℝ} (hJ : IsPreconnected J) (hJs : J ⊆ Ioo 0 1)
    (hside : ∀ p, (e p ∈ C ∧ (p.2 : ℝ) ≠ 1 / 2 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) ↔ (p.2 : ℝ) ∈ J)
    (hclosed : IsClosed (e '' {p | (p.2 : ℝ) = 1 / 2}))
    (hinj : Injective e) : IsPreconnected (C \ e '' {p | (p.2 : ℝ) = 1 / 2}) := by
  have : PreconnectedSpace ↥C := isPreconnected_iff_preconnectedSpace.1 hC
  have hAU : e '' {p | (p.2 : ℝ) = 1 / 2} ⊆ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} :=
    image_mono fun p (hp : (p.2 : ℝ) = 1 / 2) => by
      show 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1
      rw [hp]
      norm_num
  have h := isPreconnected_compl_of_nhds (X := ↥C) (A := Subtype.val ⁻¹' (e '' {p | (p.2 : ℝ) = 1
      / 2}))
    (U := Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hclosed.preimage continuous_subtype_val) (hopen.preimage continuous_subtype_val)
    (preimage_mono hAU) ?_
  · have := h.image _ continuous_subtype_val.continuousOn
    rwa [show Subtype.val '' (Subtype.val ⁻¹' (e '' {p | (p.2 : ℝ) = 1 / 2}) : Set ↥C)ᶜ =
      C \ e '' {p | (p.2 : ℝ) = 1 / 2} by ext x; simp [and_comm]] at this
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' ((Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) \
        Subtype.val ⁻¹' (e '' {p | (p.2 : ℝ) = 1 / 2})) : Set ↥C) =
        e '' (univ ×ˢ (Subtype.val ⁻¹' J)) := by
      ext x
      constructor
      · rintro ⟨⟨x, hxC⟩, ⟨⟨p, hp, rfl⟩, hne⟩, rfl⟩
        exact ⟨p, ⟨mem_univ _, (hside p).1
          ⟨hxC, fun h => hne ⟨p, h, rfl⟩, hp.1, hp.2⟩⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hside p).2 hp
        refine ⟨⟨e p, h1⟩, ⟨⟨p, ⟨h3, h4⟩, rfl⟩, ?_⟩, rfl⟩
        rintro ⟨q, hq, hqp⟩
        exact h2 (hinj hqp ▸ hq)
    rw [this]
    refine (isPreconnected_univ.prod ?_).image e hc.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun t (ht : t ∈ J) =>
        show t ∈ Icc (0 : ℝ) 1 from ⟨(hJs ht).1.le, (hJs ht).2.le⟩]
    exact hJ

omit [T2Space S] in
/-- Two disjoint open connected sets are the two components of their union. -/
private theorem card_connectedComponents_union {P Q : Set S} (hP : IsOpen P) (hQ : IsOpen Q)
    (hd : Disjoint P Q) (hPc : IsConnected P) (hQc : IsConnected Q) :
    Nat.card (ConnectedComponents ↥(P ∪ Q)) = 2 := by
  obtain ⟨p, hp⟩ := hPc.nonempty
  obtain ⟨q, hq⟩ := hQc.nonempty
  have hpre : ∀ {R : Set S}, R ⊆ P ∪ Q → IsPreconnected R → ∀ {x y : ↥(P ∪ Q)}, (x : S) ∈ R →
      (y : S) ∈ R → (ConnectedComponents.mk x : ConnectedComponents ↥(P ∪ Q)) =
        ConnectedComponents.mk y := by
    intro R hR hc x y hx hy
    have hR' : IsPreconnected (Subtype.val ⁻¹' R : Set ↥(P ∪ Q)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_val,
        inter_eq_right.2 hR]
      exact hc
    exact ConnectedComponents.coe_eq_coe'.2 (hR'.subset_connectedComponent hy hx)
  have hclopen : IsClopen (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) := by
    refine ⟨?_, hP.preimage continuous_subtype_val⟩
    rw [← isOpen_compl_iff]
    convert hQ.preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun h => x.2.resolve_left h, fun h h' => disjoint_left.1 hd h' h⟩
  refine Nat.card_eq_two_iff.2 ⟨ConnectedComponents.mk ⟨p, Or.inl hp⟩,
    ConnectedComponents.mk ⟨q, Or.inr hq⟩, fun h => disjoint_left.1 hd ?_ hq,
    eq_univ_iff_forall.2 fun z => ?_⟩
  · exact hclopen.connectedComponent_subset (show (⟨p, Or.inl hp⟩ : ↥(P ∪ Q)) ∈ _ from hp)
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rcases x.2 with hx | hx
    exacts [Or.inl (hpre subset_union_left hPc.isPreconnected hx hp),
      Or.inr (hpre subset_union_right hQc.isPreconnected hx hq)]

/-- **The bounding pair.**  The cores of two disjoint annuli with common connected sides meeting
only in the cores form a bounding pair, unless an isotopy carries one onto the other. -/
theorem isBoundingPair_of_sides {e : Bool → Circle × Icc (0 : ℝ) 1 → S}
    (he : ∀ i, IsEmbedding (e i))
    (hopen : ∀ i, IsOpen (e i '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) {C D : Set S}
    (hside : ∀ i p, ((e i p ∈ C ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e i p ∈ D ↔ 1 / 2 ≤ (p.2 : ℝ))))
    (hdisj : Disjoint (range (e false)) (range (e true))) (hC : IsClosed C) (hD : IsClosed D)
    (hcov : C ∪ D = univ) (hcap : C ∩ D = ⋃ i, e i '' {p | (p.2 : ℝ) = 1 / 2})
    (hCc : IsPreconnected C) (hDc : IsPreconnected D) (i : Bool)
    (hiso : ¬ Surface.IsotopicWithCompactSupport (e i '' {p | (p.2 : ℝ) = 1 / 2})
      (e (!i) '' {p | (p.2 : ℝ) = 1 / 2})) :
    Surface.IsBoundingPair (e i '' {p | (p.2 : ℝ) = 1 / 2})
      (e (!i) '' {p | (p.2 : ℝ) = 1 / 2}) := by
  let M : Set (Circle × Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) = 1 / 2}
  let m : Circle → Circle × Icc (0 : ℝ) 1 := fun z => (z, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hclosed : ∀ j, IsClosed (e j '' M) := fun j => ((isClosed_eq
    (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
      (he j).continuous).isClosed
  have hscc : ∀ j, Surface.IsSimpleClosedCurve (e j '' M) := fun j => by
    refine ⟨e j ∘ m, ((he j).continuous.comp (by fun_prop)).isClosedEmbedding
      ((he j).injective.comp fun z z' h => congrArg Prod.fst h) |>.isEmbedding, ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨m z, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg (e j) (Prod.ext rfl (Subtype.ext hp.symm))⟩
  have hd : ∀ j, Disjoint (e j '' M) (e (!j) '' M) := by
    have h := hdisj.mono (image_subset_range (e false) M) (image_subset_range (e true) M)
    rintro (_ | _)
    exacts [h, h.symm]
  -- a side stays connected off each core
  have hlow : ∀ j (C' : Set S), IsPreconnected C' → (∀ p, e j p ∈ C' ↔ (p.2 : ℝ) ≤ 1 / 2) →
      IsPreconnected (C' \ e j '' M) := fun j C' hc hs =>
    isPreconnected_sdiff_core (he j).continuous
      (hopen j) hc (J := Ioo 0 (1 / 2)) isPreconnected_Ioo
      (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (fun p => ⟨fun h => ⟨h.2.2.1, lt_of_le_of_ne ((hs p).1 h.1) h.2.1⟩,
        fun h => ⟨(hs p).2 h.2.le, h.2.ne, h.1, by linarith [h.2]⟩⟩)
      (hclosed j) (he j).injective
  have hupp : ∀ j (D' : Set S), IsPreconnected D' → (∀ p, e j p ∈ D' ↔ 1 / 2 ≤ (p.2 : ℝ)) →
      IsPreconnected (D' \ e j '' M) := fun j D' hc hs =>
    isPreconnected_sdiff_core (he j).continuous
      (hopen j) hc (J := Ioo (1 / 2) 1) isPreconnected_Ioo
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun p => ⟨fun h => ⟨lt_of_le_of_ne ((hs p).1 h.1) (Ne.symm h.2.1), h.2.2.2⟩,
        fun h => ⟨(hs p).2 h.1.le, h.1.ne', by linarith [h.1], h.2⟩⟩)
      (hclosed j) (he j).injective
  have hconn : ∀ j, IsConnected (e j '' M)ᶜ := by
    intro j
    let x : S := e (!j) (m 1)
    have hxC : x ∈ C \ e j '' M := ⟨(hside _ _).1.2 le_rfl,
      fun h => disjoint_left.1 (hd j) h ⟨m 1, rfl, rfl⟩⟩
    have hxD : x ∈ D \ e j '' M := ⟨(hside _ _).2.2 le_rfl, hxC.2⟩
    have h1 := hlow j C hCc fun p => (hside j p).1
    have h2 := hupp j D hDc fun p => (hside j p).2
    have h : (C \ e j '' M) ∪ (D \ e j '' M) = (e j '' M)ᶜ := by
      rw [compl_eq_univ_sdiff, ← hcov]
      ext y
      simp only [mem_union, mem_sdiff]
      tauto
    exact h ▸ ⟨⟨x, Or.inl hxC⟩, h1.union x hxC hxD h2⟩
  refine ⟨hscc i, hscc !i, hd i, hconn i, hconn !i, ?_, hiso⟩
  have hU : e i '' M ∪ e (!i) '' M = C ∩ D := by
    rw [hcap]
    ext x
    simp only [mem_union, mem_iUnion, Bool.exists_bool]
    cases i
    exacts [Iff.rfl, or_comm]
  have hr : ∀ p, e (!i) p ∉ e i '' M := by
    rintro p ⟨q, -, hq⟩
    cases i
    exacts [disjoint_left.1 hdisj ⟨q, hq⟩ (mem_range_self p),
      disjoint_left.1 hdisj ⟨p, rfl⟩ ⟨q, hq⟩]
  -- the two sides off the two cores
  have hC' : Dᶜ = (C \ e i '' M) \ e (!i) '' M := by
    rw [sdiff_sdiff, hU]
    ext x
    exact ⟨fun h => ⟨((eq_univ_iff_forall.1 hcov) x).resolve_right h, fun h' => h h'.2⟩,
      fun h h' => h.2 ⟨h.1, h'⟩⟩
  have hD' : Cᶜ = (D \ e i '' M) \ e (!i) '' M := by
    rw [sdiff_sdiff, hU]
    ext x
    exact ⟨fun h => ⟨((eq_univ_iff_forall.1 hcov) x).resolve_left h, fun h' => h h'.1⟩,
      fun h h' => h.2 ⟨h', h.1⟩⟩
  rw [hU, compl_inter, union_comm]
  refine card_connectedComponents_union hD.isOpen_compl hC.isOpen_compl
    (disjoint_left.2 fun x hx hx' => ((eq_univ_iff_forall.1 hcov) x).elim hx' hx) ?_ ?_
  · exact ⟨⟨e i (1, ⊥), fun hy => absurd ((hside i _).2.1 hy)
      (by show ¬ _ ≤ (0 : ℝ); norm_num)⟩, hC' ▸ hlow (!i) _ (hlow i C hCc fun p => (hside i p).1)
        fun p => ⟨fun h => (hside _ p).1.1 h.1, fun h => ⟨(hside _ p).1.2 h, hr p⟩⟩⟩
  · exact ⟨⟨e i (1, ⊤), fun hy => absurd ((hside i _).1.1 hy)
      (by show ¬ (1 : ℝ) ≤ _; norm_num)⟩, hD' ▸ hupp (!i) _ (hupp i D hDc fun p => (hside i p).2)
        fun p => ⟨fun h => (hside _ p).2.1 h.1, fun h => ⟨(hside _ p).2.2 h, hr p⟩⟩⟩

end StableMappingClass
