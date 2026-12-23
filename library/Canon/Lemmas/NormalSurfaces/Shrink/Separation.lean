/-
When every normal sphere is a vertex link, a sphere in coordinates separates.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.SphereFill
import Canon.Lemmas.NormalSurfaces.Pattern.NoShort
import Canon.Lemmas.NormalSurfaces.Pattern.SphereCoordinates
import Canon.Lemmas.NormalSurfaces.Shrink.ArcState
import Canon.Lemmas.NormalSurfaces.Shrink.DoubleCover

/-!
# Spheres separate when normal spheres are vertex links

A union of components of the surface of a state has exact parity when the number of its crossings
on every edge is, modulo two, the sum of labels of the two ends.  A filling of a short gap takes
away the crossings of one component in pairs on each edge, so exact parity of all unions comes
back from the filled state.  The descent ends in parallel vertex links, for which it is clear.
Applied to one sheet of the double of a sphere this colours the two sides of the sphere
(`NormalSurfaces.exists_isSideColouring`).

* `NormalSurfaces.State.HasExactComponents`: every union of components has exact parity.
* `NormalSurfaces.State.hasExactComponents`: spherical states, when normal spheres are links.

This file contains lemmas and auxiliary definitions only.
-/

open Relation Equiv StateCircles FlagSurface NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- The crossings of a set on one edge of one face. -/
def crossingsOn (Φ : Set Q.Crossing) (t : τ) (c p q : Fin 4) : Set Q.Crossing :=
  {φ | φ ∈ Φ ∧ φ.tetrahedron = t ∧ φ.face = c ∧ φ.OnEdge p q}

/-- The parities on the edges are sums of labels of the ends. -/
def HasExactParity (Φ : Set Q.Crossing) : Prop :=
  ∃ σ : τ → Fin 4 → ZMod 2, (∀ f b, b ≠ f.2 → σ (g.partner f).1 (g.vertexMap f b) = σ f.1 b) ∧
    ∀ t c p q, p ≠ q → c ≠ p → c ≠ q → ((crossingsOn Φ t c p q).ncard : ZMod 2) = σ t p + σ t q

variable (Q) in
/-- Every union of components has exact parity. -/
def HasExactComponents : Prop :=
  ∀ Φ : Set Q.Crossing, (∀ φ ψ, Q.componentSetoid φ ψ → φ ∈ Φ → ψ ∈ Φ) → HasExactParity Φ

/-- Exact parity passes to the other side. -/
theorem HasExactComponents.of_dual (h : Q.dual.HasExactComponents) : Q.HasExactComponents := by
  intro Φ hΦ
  let e := Q.crossingDualEquiv
  have hle : Q.componentSetoid ≤ Setoid.comap e Q.dual.componentSetoid :=
    flagSetoid_le (fun φ => show Q.dual.componentSetoid _ _ from
        Q.swap_endPerm φ ▸ flagSetoid_apply₀ _ _ _ _)
      (fun φ => show Q.dual.componentSetoid _ _ from
        Q.swap_sidePerm φ ▸ flagSetoid_apply₁ _ _ _ _)
      fun φ => show Q.dual.componentSetoid _ _ from
        Q.swap_sheetPerm φ ▸ flagSetoid_apply₂ _ _ _ _
  have hge : Q.dual.componentSetoid ≤ Setoid.comap e.symm Q.componentSetoid := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;>
      obtain ⟨ψ, rfl⟩ := e.surjective φ
    · rw [Setoid.comap_rel, ← Q.swap_endPerm, e.symm_apply_apply, e.symm_apply_apply]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [Setoid.comap_rel, ← Q.swap_sidePerm, e.symm_apply_apply, e.symm_apply_apply]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [Setoid.comap_rel, ← Q.swap_sheetPerm, e.symm_apply_apply, e.symm_apply_apply]
      exact flagSetoid_apply₂ _ _ _ _
  obtain ⟨σ, hσ, hpar⟩ := h (e.symm ⁻¹' Φ) fun φ ψ hφψ hφ => hΦ _ _ (hge hφψ) hφ
  refine ⟨σ, hσ, fun t c p q hpq hcp hcq => ?_⟩
  rw [← hpar t c p q hpq hcp hcq]
  congr 1
  refine Set.ncard_congr (fun φ _ => e φ) (fun φ ⟨hφ, ht, hc, he⟩ =>
      ⟨show e.symm (e φ) ∈ Φ from (e.symm_apply_apply φ).symm ▸ hφ, ht, hc,
        he.1, he.2.2, he.2.1⟩)
    (fun φ ψ _ _ hφψ => e.injective hφψ) fun φ ⟨hφ, ht, hc, he⟩ =>
      ⟨e.symm φ, ⟨hφ, ht, hc, he.1, he.2.2, he.2.1⟩, e.apply_symm_apply φ⟩

/-- The ends of a short gap lie in one component. -/
theorem IsShort.componentSetoid_sew {t : τ} {p r : Point N} (h : Q.IsShort t p r)
    (hrev : g.HasNoReversedEdge) {χ : Q.Crossing}
    (hχ : χ.far ∈ gapPoints g t p r χ.tetrahedron) :
    Q.componentSetoid χ (h.1.isRunFamily.sew χ) := by
  obtain ⟨q, hq⟩ := h.1.exists_between
  obtain ⟨a, b, hab, h0, -, -⟩ := id hq
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b hab
  obtain ⟨φ, hφt, -, hφn, -, hψt, hψn, -, hconn, -, hends, -, -⟩ :=
    h.1.exists_sewing hrev s (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  have hrun := h.1.isRunFamily
  have hsame : Q.componentSetoid φ (hrun.sew φ) :=
    (le_sup_left : circleSetoid Q.endPerm Q.sidePerm ≤ Q.componentSetoid)
      (sameCurve_iff.2 ⟨hψt.trans hφt.symm, by rw [hφt, hφn, hψn]; exact h.2,
        hφt.symm ▸ hconn⟩)
  have hcircle : circleSetoid Q.sheetPerm Q.sidePerm ≤ Q.componentSetoid :=
    circleSetoid_le (fun x => flagSetoid_apply₂ _ _ _ x) fun x => flagSetoid_apply₁ _ _ _ x
  have key' : ∀ χ : Q.Crossing, χ.far ∈ gapPoints g t p r χ.tetrahedron →
      Q.componentSetoid φ χ := fun χ hχ => (hends χ hχ).elim (fun e => hcircle e)
        fun e => Setoid.trans' _ hsame (hcircle e)
  exact Setoid.trans' _ (Setoid.symm' _ (key' χ hχ))
    (key' _ ((hrun.sew_far_mem_iff χ).2 hχ))

/-- **Exact parity comes back through a short fill.** -/
theorem HasExactComponents.of_shortFill [Finite τ] {t₀ : τ} {p₀ r₀ : Point N}
    (hs : Q.IsShort t₀ p₀ r₀) (hrev : g.HasNoReversedEdge)
    (h : (Q.fillGap t₀ p₀ r₀).HasExactComponents) : Q.HasExactComponents := by
  classical
  intro Φ hΦ
  have hrun := hs.1.isRunFamily
  have hle : flagSetoid Q.endPerm hrun.sewPerm Q.sheetPerm ≤ Q.componentSetoid := by
    refine flagSetoid_le (fun x => flagSetoid_apply₀ _ _ _ x) (fun x => ?_)
      fun x => flagSetoid_apply₂ _ _ _ x
    by_cases hx : x.far ∈ gapPoints g t₀ p₀ r₀ x.tetrahedron
    · exact hs.componentSetoid_sew hrev hx
    · rw [IsRunFamily.sewPerm_apply, hrun.sew_of_notMem hx]
      exact flagSetoid_apply₁ _ _ _ x
  obtain ⟨σ, hσ, hpar⟩ := h (hrun.unfill ⁻¹' Φ) fun φ ψ hφψ hφ =>
    hΦ _ _ (hle (hrun.componentSetoid_unfill_iff.1 hφψ)) hφ
  refine ⟨σ, hσ, fun t c p q hpq hcp hcq => ?_⟩
  rw [← hpar t c p q hpq hcp hcq]
  set G : Set Q.Crossing := {φ | φ.far ∈ gapPoints g t₀ p₀ r₀ φ.tetrahedron}
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (crossingsOn Φ t c p q) G (Set.toFinite _)
  have hkeep : (crossingsOn Φ t c p q \ G).ncard =
      (crossingsOn (hrun.unfill ⁻¹' Φ) t c p q).ncard :=
    Set.ncard_congr (fun φ hφ => hrun.fillCrossingEquiv ⟨φ, hφ.2⟩)
      (fun φ hφ => ⟨by simpa [IsRunFamily.unfill] using hφ.1.1, hφ.1.2.1, hφ.1.2.2.1, hφ.1.2.2.2⟩)
      (fun φ ψ _ _ e => congrArg Subtype.val (hrun.fillCrossingEquiv.injective e))
      fun ψ hψ => ⟨hrun.unfill ψ, ⟨⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2⟩,
        (hrun.fillCrossingEquiv.symm ψ).2⟩, hrun.fillCrossingEquiv.apply_symm_apply ψ⟩
  -- the crossings that go are sewn in pairs
  have hmem : ∀ φ ∈ crossingsOn Φ t c p q ∩ G, hrun.sew φ ∈ crossingsOn Φ t c p q ∩ G := by
    rintro φ ⟨⟨hφ, rfl, rfl, he⟩, hG⟩
    obtain ⟨-, ht, hf, hch⟩ := hrun.sew_spec hG
    have hG' : (hrun.sew φ).far ∈ gapPoints g t₀ p₀ r₀ (hrun.sew φ).tetrahedron :=
      (hrun.sew_far_mem_iff φ).2 hG
    refine ⟨⟨hΦ _ _ (hs.componentSetoid_sew hrev hG) hφ, ht, hf, he.1, fun c hc hc' => ?_,
      fun c hc hc' => ?_⟩, hG'⟩
    · exact ((hrun.onFace_of_eqvGen hch).1 (he.2.2 c hc hc')).of_adj (hrun.sew φ).adj.symm
        (hrun.inner _ _ hG')
    · exact (hrun.onFace_of_eqvGen hch).1 (he.2.2 c hc hc')
  have heven : ((crossingsOn Φ t c p q ∩ G).ncard : ZMod 2) = 0 := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_involution (fun φ _ => hrun.sew φ)
      (fun _ _ => CharTwo.add_self_eq_zero _) (fun φ _ _ => hrun.sew_ne φ)
      (fun φ hφ => by
        rw [Set.Finite.mem_toFinset] at hφ ⊢
        exact hmem φ hφ) fun φ _ => hrun.sew_sew φ
  rw [← hsplit, Nat.cast_add, heven, zero_add, hkeep]
  rfl

/-- Exact parity comes back through a step. -/
theorem HasExactComponents.of_step [Finite τ] {R : State g N} (hrev : g.HasNoReversedEdge)
    (hs : Q.Step R) (h : R.HasExactComponents) : Q.HasExactComponents := by
  rcases hs with ⟨t, p, r, hsh, rfl⟩ | ⟨t, p, r, hsh, hR⟩
  · exact h.of_shortFill hsh hrev
  · refine (HasExactComponents.of_shortFill hsh hrev ?_).of_dual
    rw [← hR]
    exact HasExactComponents.of_dual (by rwa [dual_dual])

/-- The six places of a face and a far corner at a corner, as reached one after the other. -/
theorem reaches_of_face_moves : ∀ b a c a' c' : Fin 4, a ≠ b → a ≠ c → b ≠ c → a' ≠ b → a' ≠ c' →
    b ≠ c' → (a', c') = (a, c) ∨ (a', c') = (fourthCorner a b c, c) ∨
      (a', c') = (fourthCorner a b c, a) ∨ (a', c') = (c, a) ∨
        (a', c') = (c, fourthCorner a b c) ∨ (a', c') = (a, fourthCorner a b c) := by
  decide +kernel

/-- Parallel links: the arcs at a corner with one number are one component. -/
private theorem componentSetoid_of_isArcEnd (hn : Q.HasNoReturn)
    (hT : ∀ t a a' b, a ≠ b → a' ≠ b → Q.arcCount t a b = Q.arcCount t a' b)
    {φ ψ : Q.Crossing} {b c c' : Fin 4} (hφ : φ.IsArcEnd b c) (hψ : ψ.IsArcEnd b c')
    (ht : ψ.tetrahedron = φ.tetrahedron) (hi : ψ.switchIndex b c' = φ.switchIndex b c) :
    Q.componentSetoid φ ψ := by
  have hside : ∀ {φ : Q.Crossing} {b c : Fin 4}, φ.IsArcEnd b c →
      φ.sideFlip.IsArcEnd b c ∧ φ.sideFlip.switchIndex b c = φ.switchIndex b c ∧
        φ.sideFlip.face = fourthCorner φ.face b c := by
    intro φ b c h
    obtain ⟨he, hi⟩ := h.1.sideFlip
    refine ⟨⟨he, ?_⟩, hi, eq_fourthCorner _ _ _ _ h.1.face_ne.1 h.1.face_ne.2 h.1.1
      φ.sideFlip_face_ne he.face_ne.1 he.face_ne.2⟩
    show φ.switchIndex b c < Q.arcCount φ.tetrahedron φ.sideFlip.face b
    rw [hT _ _ φ.face b he.face_ne.1 h.1.face_ne.1]
    exact h.2
  -- move from one of the six places to the next
  have next' : ∀ {χ : Q.Crossing} {e : Fin 4}, χ.IsArcEnd b e →
      ∃ χ' : Q.Crossing, Q.componentSetoid χ χ' ∧ χ'.tetrahedron = χ.tetrahedron ∧
        χ'.face = fourthCorner χ.face b e ∧ χ'.IsArcEnd b χ.face ∧
          χ'.switchIndex b χ.face = χ.switchIndex b e := by
    intro χ e hχ
    obtain ⟨h₁, h₂, h₃⟩ := hside hχ
    obtain ⟨n₁, n₂, n₃⟩ := fourthCorner_ne χ.face b e hχ.1.face_ne.1 hχ.1.face_ne.2 hχ.1.1
    obtain ⟨h₄, h₅⟩ := h₁.endFlip hn (d := χ.face) (h₃ ▸ n₁) hχ.1.face_ne.1.symm
      hχ.1.face_ne.2.symm
    exact ⟨χ.sideFlip.endFlip, Setoid.trans' _ (flagSetoid_apply₁ _ _ _ χ)
      (flagSetoid_apply₀ _ _ _ _), χ.sideFlip.isOtherEnd_endFlip.2.1,
      χ.sideFlip.isOtherEnd_endFlip.2.2.1.trans h₃, h₄, h₅.trans h₂⟩
  have fin : ∀ {χ : Q.Crossing} {e : Fin 4}, χ.IsArcEnd b e →
      χ.tetrahedron = φ.tetrahedron → χ.switchIndex b e = φ.switchIndex b c →
        (ψ.face, c') = (χ.face, e) ∨ (ψ.face, c') = (fourthCorner χ.face b e, e) →
          Q.componentSetoid χ ψ := by
    intro χ e hχ hχt hχi hh
    rcases hh with hh | hh <;> obtain ⟨hf, rfl⟩ := Prod.mk.inj hh
    · rw [hψ.1.eq_of_switchIndex hχ.1 (ht.trans hχt.symm) hf (hi.trans hχi.symm)]
    · obtain ⟨h₁, h₂, h₃⟩ := hside hχ
      rw [hψ.1.eq_of_switchIndex h₁.1 (ht.trans hχt.symm) (hf.trans h₃.symm)
        (hi.trans (h₂.trans hχi).symm)]
      exact flagSetoid_apply₁ _ _ _ χ
  obtain ⟨φ₁, hc₁, ht₁, hf₁, he₁, hi₁⟩ := next' hφ
  obtain ⟨φ₂, hc₂, ht₂, hf₂, he₂, hi₂⟩ := next' he₁
  have k := reaches_of_face_moves b φ.face c ψ.face c' hφ.1.face_ne.1 hφ.1.face_ne.2 hφ.1.1
    hψ.1.face_ne.1 hψ.1.face_ne.2 hψ.1.1
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      fourthCorner (fourthCorner a b c) b a = c ∧
        fourthCorner c b (fourthCorner a b c) = a := by decide +kernel
  obtain ⟨k₁, k₂⟩ := key φ.face b c hφ.1.face_ne.1 hφ.1.face_ne.2 hφ.1.1
  rw [hf₁] at hf₂ he₂ hi₂
  rw [k₁] at hf₂
  rcases k with e | e | e | e | e | e
  · exact fin hφ rfl rfl (Or.inl e)
  · exact fin hφ rfl rfl (Or.inr e)
  · exact Setoid.trans' _ hc₁ (fin he₁ ht₁ hi₁ (Or.inl (by rw [hf₁]; exact e)))
  · exact Setoid.trans' _ hc₁ (fin he₁ ht₁ hi₁ (Or.inr (by rw [hf₁, k₁]; exact e)))
  · exact Setoid.trans' _ hc₁ (Setoid.trans' _ hc₂
      (fin he₂ (ht₂.trans ht₁) (hi₂.trans hi₁) (Or.inl (by rw [hf₂]; exact e))))
  · exact Setoid.trans' _ hc₁ (Setoid.trans' _ hc₂
      (fin he₂ (ht₂.trans ht₁) (hi₂.trans hi₁) (Or.inr (by rw [hf₂, k₂]; exact e))))

/-- **Parallel links have exact parity.** -/
theorem hasExactComponents_of_arcCount [Finite τ] (hn : Q.HasNoReturn)
    (hT : ∀ t a a' b, a ≠ b → a' ≠ b → Q.arcCount t a b = Q.arcCount t a' b) :
    Q.HasExactComponents := by
  classical
  intro Φ hΦ
  -- the arcs at a corner with one number are one component
  have hsame := fun {φ ψ : Q.Crossing} {b c c' : Fin 4} =>
    componentSetoid_of_isArcEnd (φ := φ) (ψ := ψ) (b := b) (c := c) (c' := c') hn hT
  let I : τ → Fin 4 → Set ℕ := fun t b =>
    {i | ∃ φ ∈ Φ, ∃ c, φ.tetrahedron = t ∧ φ.IsArcEnd b c ∧ φ.switchIndex b c = i}
  refine ⟨fun t b => ((I t b).ncard : ZMod 2), fun f b hb => ?_, fun t a p q hpq hap haq => ?_⟩
  · have hsub : ∀ (f : τ × Fin 4) (b : Fin 4), b ≠ f.2 →
        I f.1 b ⊆ I (g.partner f).1 (g.vertexMap f b) := by
      rintro f b hb _ ⟨φ, hφ, c, ht, hc, rfl⟩
      -- an arc with the same number in the face
      obtain ⟨d, e, hbd, hbe, hfd, hfe, hde⟩ := exists_otherCorners b f.2 hb
      have hlt : φ.switchIndex b c < Q.arcCount f.1 f.2 b := by
        rw [← ht, hT _ _ φ.face b hb.symm hc.1.face_ne.1]
        exact hc.2
      obtain ⟨χ, hχt, hχf, hχe, hχi⟩ := Q.exists_crossing f.1 hbd hb.symm hfd
        (i := φ.switchIndex b c)
        (hlt.trans_le (by rw [hn.switchCount_eq hbd hb.symm hfd]; exact Nat.le_add_right _ _))
      have hχ : χ.IsArcEnd b d := ⟨hχe, by rw [hχi, hχt, hχf]; exact hlt⟩
      have hχΦ : χ ∈ Φ := hΦ _ _ (hsame hc hχ (hχt.trans ht.symm) hχi) hφ
      obtain ⟨he, hi⟩ := hχe.sheetFlip
      have hf : (χ.tetrahedron, χ.face) = f := Prod.ext hχt hχf
      rw [hf] at he hi
      refine ⟨χ.sheetFlip, hΦ _ _ (flagSetoid_apply₂ _ _ _ χ) hχΦ, g.vertexMap f d,
        congrArg (fun k => (g.partner k).1) hf, ⟨he, ?_⟩, hi.trans hχi⟩
      rw [hi, hχi]
      change _ < Q.arcCount (g.partner (χ.tetrahedron, χ.face)).1
        (g.partner (χ.tetrahedron, χ.face)).2 _
      rw [hf, arcCount_map]
      exact hlt
    have h₁ := hsub (g.partner f) (g.vertexMap f b)
      (g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hb)
    rw [g.partner_partner, g.vertexMap_partner, Perm.inv_def, Equiv.symm_apply_apply] at h₁
    simp only [Set.Subset.antisymm (hsub f b hb) h₁]
  · -- the crossings of the edge end arcs at either corner
    have hat : ∀ {p q : Fin 4}, p ≠ q → a ≠ p → a ≠ q →
        {φ ∈ crossingsOn Φ t a p q | φ.switchIndex p q < Q.arcCount t a p}.ncard =
          (I t p).ncard := by
      intro p q hpq hap haq
      refine Set.ncard_congr (fun φ _ => φ.switchIndex p q) ?_ ?_ ?_
      · rintro φ ⟨⟨hφ, rfl, rfl, he⟩, hlt⟩
        exact ⟨φ, hφ, q, rfl, ⟨he, hlt⟩, rfl⟩
      · rintro φ ψ ⟨⟨-, ht, hf, he⟩, -⟩ ⟨⟨-, ht', hf', he'⟩, -⟩ e
        exact he.eq_of_switchIndex he' (ht.trans ht'.symm) (hf.trans hf'.symm) e
      · rintro _ ⟨φ, hφ, c, rfl, hc, rfl⟩
        have hlt : φ.switchIndex p c < Q.arcCount φ.tetrahedron a p := by
          rw [hT _ _ φ.face p hap hc.1.face_ne.1]
          exact hc.2
        obtain ⟨χ, hχt, hχf, hχe, hχi⟩ := Q.exists_crossing φ.tetrahedron hpq hap haq
          (i := φ.switchIndex p c)
          (hlt.trans_le (by rw [hn.switchCount_eq hpq hap haq]; exact Nat.le_add_right _ _))
        have hlt' : χ.switchIndex p q < Q.arcCount φ.tetrahedron a p := by
          rw [hχi]; exact hlt
        exact ⟨χ, ⟨⟨hΦ _ _ (hsame hc ⟨hχe, by rw [hχi, hχt, hχf]; exact hlt⟩ hχt hχi) hφ, hχt,
          hχf, hχe⟩, hlt'⟩, hχi⟩
    have hu : crossingsOn Φ t a p q =
        {φ ∈ crossingsOn Φ t a p q | φ.switchIndex p q < Q.arcCount t a p} ∪
          {φ ∈ crossingsOn Φ t a q p | φ.switchIndex q p < Q.arcCount t a q} := by
      ext φ
      simp only [crossingsOn, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hφ, rfl, rfl, he⟩
        have := he.switchIndex_reverse
        have := hn.switchCount_eq (t := φ.tetrahedron) hpq hap haq
        by_cases hlt : φ.switchIndex p q < Q.arcCount φ.tetrahedron φ.face p
        · exact Or.inl ⟨⟨hφ, rfl, rfl, he⟩, hlt⟩
        · exact Or.inr ⟨⟨hφ, rfl, rfl, he.symm⟩, by omega⟩
      · rintro (⟨h, -⟩ | ⟨⟨hφ, ht, hf, he⟩, -⟩)
        · exact h
        · exact ⟨hφ, ht, hf, he.symm⟩
    have hd : Disjoint {φ ∈ crossingsOn Φ t a p q | φ.switchIndex p q < Q.arcCount t a p}
        {φ ∈ crossingsOn Φ t a q p | φ.switchIndex q p < Q.arcCount t a q} := by
      refine Set.disjoint_left.2 ?_
      rintro φ ⟨⟨-, rfl, rfl, he⟩, h₁⟩ ⟨-, h₂⟩
      have := he.switchIndex_reverse
      have := hn.switchCount_eq (t := φ.tetrahedron) hpq hap haq
      omega
    rw [hu, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Nat.cast_add,
      hat hpq hap haq, hat hpq.symm haq hap]

/-- A closed open spherical state has the same arcs at a corner in every face. -/
theorem arcCount_eq_of_isClosed {n : ℕ} {g : TetrahedralGluing (Fin n)} {Q : State g N}
    (hc : Q.IsClosed) (ho : Q.IsOpen) (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {t : Fin n} {a a' b : Fin 4} (ha : a ≠ b) (ha' : a' ≠ b) :
    Q.arcCount t a b = Q.arcCount t a' b := by
  classical
  obtain ⟨x, hx, hxc, hx0⟩ := exists_hasArcs hc ho
  obtain ⟨L, hL, -, hL'⟩ := hx.exists_eq_sum_spheres (hasNoReturn_of_isClosed_of_isOpen hc ho)
    hxc (fun t k hk => (hx0 t k hk).trans_le zero_le_one) hrev hs
  have hlink : ∀ c ∈ L, arcSum c (t, a) b = arcSum c (t, a') b := by
    intro c hm
    obtain ⟨hcs, hcon, hle, hχ⟩ := hL' c hm
    have hoct : octagonCount c = 0 := Finset.sum_eq_zero fun s _ => by
      have h : ∀ k : Fin 10, 7 ≤ k.val → c (s, k) = 0 := fun k hk =>
        Nat.le_zero.1 ((hle (s, k)).trans_eq (hx0 s k hk))
      simp [h 7 (by decide), h 8 (by decide), h 9 (by decide)]
    obtain ⟨w, rfl⟩ := (g.isCellDictionary hrev).exists_eq_linkCoordinates hN
      ((g.solvesAll_matchingEquations_iff c).2 hcs) (hxc.mono hle) hoct hcon hχ
    rw [g.arcSum_linkCoordinates_eq, g.arcSum_linkCoordinates_eq]
    simp [ha, ha']
  rw [← hx (t, a) b, ← hx (t, a') b, ← hL]
  clear hL hL'
  induction L using Multiset.induction with
  | empty => simp [arcSum]
  | cons c L ih =>
    rw [Multiset.sum_cons, arcSum_add, arcSum_add, hlink c (Multiset.mem_cons_self _ _),
      ih fun c hc => hlink c (Multiset.mem_cons_of_mem hc)]

/-- **Every union of components of a spherical state has exact parity** when the normal spheres
are vertex links. -/
theorem hasExactComponents {n : ℕ} {g : TetrahedralGluing (Fin n)} (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {Q : State g N} (hs : Q.IsSpherical) : Q.HasExactComponents := by
  induction hw : Q.weight using Nat.strong_induction_on generalizing Q with
  | _ w ih =>
    by_cases h : ∀ R, ¬ Q.Step R
    · obtain ⟨hc, ho⟩ := forall_not_step_iff.1 h
      exact hasExactComponents_of_arcCount (hasNoReturn_of_isClosed_of_isOpen hc ho)
        fun t a a' b ha ha' => arcCount_eq_of_isClosed hc ho hrev hs hN ha ha'
    · simp only [not_forall, not_not] at h
      obtain ⟨R, hR⟩ := h
      exact (ih _ (hw ▸ weight_lt_of_step hR) (isSpherical_of_step hrev hs hR) rfl).of_step hrev hR

end State

/-- Different points of an edge have different flags in a face. -/
theorem flagAt_inj {τ : Type} {x : τ × Fin 10 → ℕ} {o : OrientedEdge τ} {c : Fin 4}
    {hca : c ≠ o.1.2.1} {hcb : c ≠ o.1.2.2} {i j : ℕ} {hi : i < edgeCount x o}
    {hj : j < edgeCount x o} (h : flagAt x o c hca hcb i hi = flagAt x o c hca hcb j hj) :
    i = j := by
  by_cases h₁ : i < arcSum x (o.1.1, c) o.1.2.1 <;>
    by_cases h₂ : j < arcSum x (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt _ _ _ _ _ _ h₁, flagAt_of_lt _ _ _ _ _ _ h₂] at h
    exact congrArg CellFlag.index h
  · obtain ⟨_, e⟩ := flagAt_of_not_lt o c hca hcb j hj h₂
    rw [flagAt_of_lt _ _ _ _ _ _ h₁, e] at h
    exact absurd (congrArg CellFlag.corner h) o.2
  · obtain ⟨_, e⟩ := flagAt_of_not_lt o c hca hcb i hi h₁
    rw [flagAt_of_lt _ _ _ _ _ _ h₂, e] at h
    exact absurd (congrArg CellFlag.corner h).symm o.2
  · obtain ⟨_, e⟩ := flagAt_of_not_lt o c hca hcb i hi h₁
    obtain ⟨_, e'⟩ := flagAt_of_not_lt o c hca hcb j hj h₂
    rw [e, e'] at h
    have := congrArg CellFlag.index h
    simp only [oppositeIndex] at this
    omega

/-- **A sphere in coordinates separates when the normal spheres are vertex links**: the corners
can be coloured so that along every edge the colours differ as the number of crossings is odd. -/
theorem exists_isSideColouring {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {x : Fin n × Fin 10 → ℕ} (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hcon : g.IsConnectedCoordinates x) (hχ : g.HasEulerCharacteristic x 2) :
    ∃ σ, IsSideColouring g (arcSum x) σ := by
  classical
  let m := ∑ f : Fin n × Fin 4, ∑ b, arcSum x f b
  have hA : IsArcSystem g m (arcSum (x + x)) := by
    refine ⟨fun f => arcSum_self _ _ _, fun t a c b d hbd hab had hcb hcd => ?_, fun f b => ?_,
      fun t a b d hbd hab had => ?_⟩
    · rw [← edgeCount_eq (x + x) ⟨(t, b, d), hbd⟩ hab had,
        ← edgeCount_eq (x + x) ⟨(t, b, d), hbd⟩ hcb hcd]
    · exact (DoubleCover.matching_double g hx f b).symm
    · have h₁ : arcSum x (t, a) b + arcSum x (t, a) d ≤ ∑ b', arcSum x (t, a) b' := by
        rw [← Finset.sum_pair (f := fun b' => arcSum x (t, a) b') hbd]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h₂ : ∑ b', arcSum x (t, a) b' ≤ m :=
        Finset.single_le_sum (f := fun f => ∑ b', arcSum x f b') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (t, a))
      rw [arcSum_add, arcSum_add]
      omega
  have hσ : IsSideColouring g (arcSum (x + x)) fun _ _ => 0 :=
    ⟨fun _ _ _ => rfl, fun t a b d hbd hab had => by
      rw [arcSum_add, arcSum_add]
      simp [CharTwo.add_self_eq_zero]⟩
  let Z := coordinateState hA hσ
  have hn : Z.HasNoReturn := hasNoReturn_coordinateState hA hσ
  have hxZ : Z.HasArcs (x + x) := hasArcs_coordinateState hA hσ
  obtain ⟨hE, S, hS, hone⟩ := DoubleCover.exists_sheet g hx hrev hc hoct hcon hχ
  have hsph : Z.IsSpherical := by
    unfold State.IsSpherical
    rw [State.HasArcs.chi_eq hxZ hn, State.HasArcs.numComponents_eq hxZ hn]
    exact hE
  let e := State.HasArcs.flagEquiv hxZ hn
  have hle : Z.componentSetoid ≤ Setoid.comap e (flagSetoid (endPerm (x + x)) (sidePerm (x + x))
      (g.sheetPerm (State.HasArcs.matching hxZ))) := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> rw [Setoid.comap_rel]
    · rw [State.HasArcs.flagEquiv_endPerm hxZ hn]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [State.HasArcs.flagEquiv_sidePerm hxZ hn]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [State.HasArcs.flagEquiv_sheetPerm hxZ hn]
      exact flagSetoid_apply₂ _ _ _ _
  obtain ⟨σ, hσmap, hpar⟩ := State.hasExactComponents hrev hN hsph (e ⁻¹' S)
    fun φ ψ h hφ => hS _ _ (hle h) hφ
  refine ⟨σ, hσmap, fun t a b d hbd hab had => ?_⟩
  rw [← hpar t a b d hbd hab had, ← Nat.cast_add,
    ← edgeCount_eq x ⟨(t, b, d), hbd⟩ hab had]
  congr 1
  -- the sheet meets each of the crossings of the edge once
  set W := edgeCount x ⟨(t, b, d), hbd⟩ with hW
  have hW2 : edgeCount (x + x) ⟨(t, b, d), hbd⟩ = 2 * W := by rw [edgeCount_add]; omega
  have hflag : ∀ {φ : Z.Crossing} (ht : φ.tetrahedron = t) (hf : φ.face = a)
      (he : φ.OnEdge b d), ∃ h, DoubleCover.proj (e φ) =
        flagAt x ⟨(t, b, d), hbd⟩ a hab had (φ.switchIndex b d / 2) h := by
    intro φ ht hf he
    subst ht hf
    have h := he.switchIndex_lt
    rw [← State.HasArcs.edgeCount_eq hxZ hn ⟨(φ.tetrahedron, b, d), hbd⟩, hW2] at h
    exact ⟨by omega, (congrArg DoubleCover.proj
      (State.HasArcs.toFlag_eq_flagAt hxZ hn he)).trans (DoubleCover.proj_flagAt _ _ _ _ _ _)⟩
  rw [show W = (Set.Iio W).ncard by rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]]
  refine Set.ncard_congr (fun φ _ => φ.switchIndex b d / 2) ?_ ?_ ?_
  · rintro φ ⟨-, ht, hf, he⟩
    exact (hflag ht hf he).choose
  · rintro φ ψ ⟨hφ, ht, hf, he⟩ ⟨hψ, ht', hf', he'⟩ hij
    obtain ⟨h₁, e₁⟩ := hflag ht hf he
    obtain ⟨h₂, e₂⟩ := hflag ht' hf' he'
    refine e.injective ((hone _).unique ⟨rfl, hφ⟩ ⟨?_, hψ⟩)
    rw [e₁, e₂]
    simp only [show φ.switchIndex b d / 2 = ψ.switchIndex b d / 2 from hij]
  · intro i (hi : i < edgeCount x ⟨(t, b, d), hbd⟩)
    obtain ⟨ψ, ⟨hψ, hψS⟩, -⟩ := hone (flagAt x ⟨(t, b, d), hbd⟩ a hab had i hi)
    obtain ⟨φ, rfl⟩ := e.surjective ψ
    obtain ⟨b', c', hφ⟩ := φ.exists_isArcEnd hn
    have htf := congrArg (fun ψ : CellFlag x => (ψ.tetrahedron, ψ.face, ψ.corner, ψ.far)) hψ
    simp only [DoubleCover.proj, e, State.HasArcs.flagEquiv, Equiv.ofBijective_apply,
      State.HasArcs.toFlag_eq hxZ hn hφ] at htf
    have hcases : φ.tetrahedron = t ∧ φ.face = a ∧ φ.OnEdge b d := by
      by_cases hlt : i < arcSum x (t, a) b
      · rw [flagAt_of_lt _ _ _ _ _ _ hlt] at htf
        simp only [Prod.mk.injEq] at htf
        obtain ⟨h₁, h₂, rfl, rfl⟩ := htf
        exact ⟨h₁, h₂, hφ.1⟩
      · obtain ⟨_, e'⟩ := flagAt_of_not_lt (x := x) ⟨(t, b, d), hbd⟩ a hab had i hi hlt
        rw [e'] at htf
        simp only [Prod.mk.injEq] at htf
        obtain ⟨h₁, h₂, rfl, rfl⟩ := htf
        exact ⟨h₁, h₂, hφ.1.symm⟩
    obtain ⟨ht, hf, he⟩ := hcases
    obtain ⟨h₁, e₁⟩ := hflag ht hf he
    exact ⟨φ, ⟨hψS, ht, hf, he⟩, flagAt_inj (e₁.symm.trans hψ)⟩

end NormalSurfaces
