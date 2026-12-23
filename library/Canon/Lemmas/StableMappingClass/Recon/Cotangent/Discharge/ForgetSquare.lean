/-
Forgetting a point commutes with gluing.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# Forgetting and gluing

A stabilisation of a curve gives one of the curve glued at points that stay: the component to be
contracted and its special points are the same, and a node at the contracted component joins the
branch that took over the label.  So forgetting a point of a piece commutes with gluing.

## Main results

* `forget_comp_glueSepLeft`, `forget_comp_glueSepRight`, `forget_comp_glueNonsepNew`.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g g' g₁ g₂ n n₁ n₂ : ℕ}

/-- An end `x` of a node or a mark of a curve with a component `P` to be contracted is the end `y`
itself, or it is on `P`, joined at another point of `P` to `y`. -/
def IsTrackedEnd {Z : Type} (N : Set (Sym2 Z)) (P : Set Z) (x y : Z) : Prop :=
  (x ∉ P ∧ y = x) ∨ (x ∈ P ∧ ∃ p ∈ P, s(y, p) ∈ N)

/-- The pairs which stay when `P` is contracted and those which are joined through it. -/
theorem stabilised_union_singleton {Z : Type} {N : Set (Sym2 Z)} {P : Set Z} {x₁ x₂ z₁ z₂ : Z}
    (hN : ∀ z ∈ N, x₁ ∉ z ∧ x₂ ∉ z) (hP₁ : x₁ ∈ P → ∀ p ∈ P, ∀ q ∈ P, ∀ a b,
      s(a, p) ∈ N → s(b, q) ∈ N → p = q ∧ a = b ∧ a ∉ P)
    (hP₂ : x₂ ∉ P) (h₁ : IsTrackedEnd N P x₁ z₁) (hz₂ : z₂ = x₂) :
    {z ∈ N ∪ {s(x₁, x₂)} | ∀ p ∈ z, p ∉ P} ∪
        {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧ s(a, p) ∈ N ∪ {s(x₁, x₂)} ∧
          s(b, q) ∈ N ∪ {s(x₁, x₂)} ∧ z = s(a, b)} =
      {z ∈ N | ∀ p ∈ z, p ∉ P} ∪
        {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧ s(a, p) ∈ N ∧ s(b, q) ∈ N ∧
          z = s(a, b)} ∪ {s(z₁, z₂)} := by
  subst hz₂
  -- an end on `P` of the new pair is `x₁`, with partner `x₂`
  have hnew : ∀ {a p : Z}, p ∈ P → s(a, p) = s(x₁, z₂) → a = z₂ ∧ p = x₁ := fun {a p} hp he => by
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd hp hP₂, ⟨rfl, rfl⟩]
  rcases h₁ with ⟨hx, rfl⟩ | ⟨hx, p₀, hp₀, hz⟩
  · ext z
    constructor
    · rintro (⟨hz | rfl, hout⟩ | ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, rfl⟩)
      · exact Or.inl (Or.inl ⟨hz, hout⟩)
      · exact Or.inr rfl
      · rcases hap with hap | hap
        · rcases hbq with hbq | hbq
          · exact Or.inl (Or.inr ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, rfl⟩)
          · exact absurd hq ((hnew hq hbq).2 ▸ hx)
        · exact absurd hp ((hnew hp hap).2 ▸ hx)
    · rintro ((⟨hz, hout⟩ | ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, rfl⟩) | rfl)
      · exact Or.inl ⟨Or.inl hz, hout⟩
      · exact Or.inr ⟨a, b, p, q, hp, hq, hpq, ha, hb, Or.inl hap, Or.inl hbq, rfl⟩
      · refine Or.inl ⟨Or.inr rfl, fun p hp => ?_⟩
        rcases Sym2.mem_iff.1 hp with rfl | rfl
        exacts [hx, hP₂]
  have honly := hP₁ hx p₀ hp₀
  have hne : p₀ ≠ x₁ := fun he => (hN _ hz).1 (he ▸ Sym2.mem_mk_right _ _)
  have hz₁ : z₁ ∉ P := (honly p₀ hp₀ _ _ hz hz).2.2
  ext z
  constructor
  · rintro (⟨hz' | rfl, hout⟩ | ⟨a, b, p, q, hp, hq, hpq, -, -, hap, hbq, rfl⟩)
    · exact Or.inl (Or.inl ⟨hz', hout⟩)
    · exact absurd hx (hout _ (Sym2.mem_mk_left _ _))
    · rcases hap with hap | hap <;> rcases hbq with hbq | hbq
      · exact absurd (hP₁ hx p hp q hq a b hap hbq).1 hpq
      · obtain ⟨rfl, rfl⟩ := hnew hq hbq
        obtain ⟨-, rfl, -⟩ := honly p hp _ _ hz hap
        exact Or.inr rfl
      · obtain ⟨rfl, rfl⟩ := hnew hp hap
        obtain ⟨-, rfl, -⟩ := honly q hq _ _ hz hbq
        exact Or.inr Sym2.eq_swap
      · exact absurd ((hnew hp hap).2.trans (hnew hq hbq).2.symm) hpq
  · rintro ((⟨hz', hout⟩ | ⟨a, b, p, q, hp, hq, hpq, -, -, hap, hbq, rfl⟩) | rfl)
    · exact Or.inl ⟨Or.inl hz', hout⟩
    · exact absurd (hP₁ hx p hp q hq a b hap hbq).1 hpq
    · exact Or.inr ⟨z₁, z₂, p₀, x₁, hp₀, hx, hne, hz₁, hP₂, Or.inl hz,
        Or.inr Sym2.eq_swap, rfl⟩

/-- **A stabilisation after a node is added**: the new node joins the ends that take over. -/
theorem isStabilisation_of_join {D' : StableNodalCurve g (n + 1)} {D : StableNodalCurve g n}
    (k : D.carrier → D'.carrier) (hkd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hke : IsOpenEmbedding k)
    {P : Set D'.carrier} (hPc : P = connectedComponent (D'.mark (Fin.last n)))
    (hg : Surface.genus P = 0) (hcard : ((range D'.mark ∪ D'.branchSet) ∩ P).ncard = 3)
    (hr : range k = Pᶜ) {N : Set (Sym2 D'.carrier)} {N₀ : Set (Sym2 D.carrier)}
    {x₁ x₂ : D'.carrier} {y₁ y₂ : D.carrier}
    (hD' : D'.nodePairs = N ∪ {s(x₁, x₂)}) (hnew : s(x₁, x₂) ∉ N)
    (hD : D.nodePairs = N₀ ∪ {s(y₁, y₂)})
    (hN₀ : Sym2.map k '' N₀ = {z ∈ N | ∀ p ∈ z, p ∉ P} ∪
      {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧ s(a, p) ∈ N ∧ s(b, q) ∈ N ∧
        z = s(a, b)})
    (h₁ : IsTrackedEnd N P x₁ (k y₁)) (hx₂ : x₂ ∉ P) (hy₂ : k y₂ = x₂)
    (hm : ∀ j, IsTrackedEnd N P (D'.mark j.castSucc) (k (D.mark j))) :
    D'.IsStabilisation D := by
  subst hPc
  set K := connectedComponent (D'.mark (Fin.last n)) with hK
  have hmem : s(x₁, x₂) ∈ D'.nodePairs := hD' ▸ Or.inr rfl
  have hbr : ∀ {a b : D'.carrier}, s(a, b) ∈ D'.nodePairs → b ∈ D'.branchSet := fun hab =>
    mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_right _ _⟩
  have hsub : ∀ {z}, z ∈ N → z ∈ D'.nodePairs := fun hz => hD' ▸ Or.inl hz
  have hN : ∀ z ∈ N, x₁ ∉ z ∧ x₂ ∉ z := fun z hz =>
    ⟨fun h => hnew (eq_of_mem_nodePairs (hsub hz) hmem h (Sym2.mem_mk_left _ _) ▸ hz),
      fun h => hnew (eq_of_mem_nodePairs (hsub hz) hmem h (Sym2.mem_mk_right _ _) ▸ hz)⟩
  refine ⟨k, hkd, hke, Or.inr ⟨K, rfl, hg, hcard, hr, ?_, fun j => ?_⟩⟩
  · rw [hD', hD, image_union, image_singleton, Sym2.map_mk, hN₀,
      stabilised_union_singleton hN (fun hx p hp q hq a b ha hb => ?_) hx₂ h₁ hy₂]
    have hx₁b : x₁ ∈ D'.branchSet := hbr (Sym2.eq_swap ▸ hmem)
    have hfin := ((finite_range D'.mark).union (finite_branchSet D')).inter_of_left K
    have key : ∀ r, r ∈ K → r ∈ D'.branchSet → r ≠ x₁ →
        ({D'.mark (Fin.last n), x₁, r} : Set D'.carrier) =
          (range D'.mark ∪ D'.branchSet) ∩ K := fun r hrK hrb hne => by
      refine eq_of_subset_of_ncard_le ?_ (le_of_eq ?_) hfin
      · rintro y (rfl | rfl | rfl)
        exacts [⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩, ⟨Or.inr hx₁b, hx⟩, ⟨Or.inr hrb, hrK⟩]
      · rw [hcard, ncard_insert_of_notMem, ncard_pair hne.symm]
        rintro (he | he)
        exacts [mark_notMem_branchSet D' _ (he ▸ hx₁b), mark_notMem_branchSet D' _ (he ▸ hrb)]
    have hpq : p = q := by
      have hq' : q ∈ ({D'.mark (Fin.last n), x₁, p} : Set D'.carrier) :=
        (key p hp (hbr (hsub ha)) fun he => (hN _ ha).1 (he ▸ Sym2.mem_mk_right _ _)).superset
          ⟨Or.inr (hbr (hsub hb)), hq⟩
      rcases hq' with rfl | rfl | rfl
      exacts [absurd (hbr (hsub hb)) (mark_notMem_branchSet D' _),
        absurd (Sym2.mem_mk_right _ _) (hN _ hb).1, rfl]
    subst hpq
    refine ⟨rfl, eq_of_pairs (hsub ha) (hsub hb), fun haK => ?_⟩
    have ha' : a ∈ ({D'.mark (Fin.last n), x₁, p} : Set D'.carrier) :=
      (key p hp (hbr (hsub ha)) fun he => (hN _ ha).1 (he ▸ Sym2.mem_mk_right _ _)).superset
        ⟨Or.inr (hbr (Sym2.eq_swap ▸ hsub ha)), haK⟩
    rcases ha' with rfl | rfl | rfl
    exacts [mark_notMem_branchSet D' _ (hbr (Sym2.eq_swap ▸ hsub ha)),
      (hN _ ha).1 (Sym2.mem_mk_left _ _),
      not_isDiag_of_mem_nodePairs (hsub ha) (Sym2.mk_isDiag_iff.2 rfl)]
  · exact (hm j).imp id fun ⟨h, p, hp, hz⟩ => ⟨h, p, hp, hsub hz⟩

/-- Contracting commutes with adding pairs away from the component. -/
theorem image_stabilised {Z W : Type} {φ : Z → W} (hφ : Injective φ) {N : Set (Sym2 Z)}
    {P : Set Z} {R : Set (Sym2 W)} (hR : ∀ z ∈ R, ∀ p ∈ z, p ∉ φ '' P) :
    Sym2.map φ '' ({z ∈ N | ∀ p ∈ z, p ∉ P} ∪
        {z | ∃ a b p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ a ∉ P ∧ b ∉ P ∧ s(a, p) ∈ N ∧ s(b, q) ∈ N ∧
          z = s(a, b)}) ∪ R =
      {z ∈ Sym2.map φ '' N ∪ R | ∀ p ∈ z, p ∉ φ '' P} ∪
        {z | ∃ a b p q, p ∈ φ '' P ∧ q ∈ φ '' P ∧ p ≠ q ∧ a ∉ φ '' P ∧ b ∉ φ '' P ∧
          s(a, p) ∈ Sym2.map φ '' N ∪ R ∧ s(b, q) ∈ Sym2.map φ '' N ∪ R ∧ z = s(a, b)} := by
  have hmem : ∀ {x}, φ x ∈ φ '' P ↔ x ∈ P := hφ.mem_set_image
  have hback : ∀ {a p}, φ p ∈ φ '' P → s(a, φ p) ∈ Sym2.map φ '' N ∪ R →
      ∃ a₀, φ a₀ = a ∧ s(a₀, p) ∈ N := fun {a p} hp h => by
    obtain ⟨w, hw, he⟩ := h.resolve_right fun h => hR _ h _ (Sym2.mem_mk_right _ _) hp
    induction w using Sym2.ind with
    | h u v =>
      rcases Sym2.eq_iff.1 ((Sym2.map_mk φ u v).symm.trans he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [⟨u, h₁, hφ h₂ ▸ hw⟩, ⟨v, h₂, hφ h₁ ▸ Sym2.eq_swap ▸ hw⟩]
  ext z
  constructor
  · rintro (⟨w, ⟨hw, hout⟩ | ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, rfl⟩, rfl⟩ | hz)
    · refine Or.inl ⟨Or.inl ⟨w, hw, rfl⟩, fun p hp hpP => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
      exact hout x hx (hmem.1 hpP)
    · exact Or.inr ⟨φ a, φ b, φ p, φ q, hmem.2 hp, hmem.2 hq, hφ.ne hpq, mt hmem.1 ha,
        mt hmem.1 hb, Or.inl ⟨_, hap, Sym2.map_mk _ _ _⟩, Or.inl ⟨_, hbq, Sym2.map_mk _ _ _⟩,
        Sym2.map_mk _ _ _⟩
    · exact Or.inl ⟨Or.inr hz, hR z hz⟩
  · rintro (⟨⟨w, hw, rfl⟩ | hz, hout⟩ |
      ⟨a, b, _, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hpq, ha, hb, hap, hbq, rfl⟩)
    · exact Or.inl ⟨w, Or.inl ⟨hw, fun p hp hpP =>
        hout _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩) (hmem.2 hpP)⟩, rfl⟩
    · exact Or.inr hz
    · obtain ⟨a, rfl, hap'⟩ := hback (hmem.2 hp) hap
      obtain ⟨b, rfl, hbq'⟩ := hback (hmem.2 hq) hbq
      exact Or.inl ⟨_, Or.inr ⟨a, b, p, q, hp, hq, fun h => hpq (congrArg φ h), mt hmem.2 ha,
        mt hmem.2 hb, hap', hbq', rfl⟩, Sym2.map_mk _ _ _⟩

/-- The component to be contracted on a clopen part carrying its special points. -/
theorem component_image {A : StableNodalCurve g' (n₁ + 1)} {D : StableNodalCurve g (n + 1)}
    {φ : A.carrier → D.carrier} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ))
    (hlast : D.mark (Fin.last n) = φ (A.mark (Fin.last n₁)))
    (hS : φ ⁻¹' specialPoints D.nodePairs D.mark = specialPoints A.nodePairs A.mark)
    (hg : Surface.genus (connectedComponent (A.mark (Fin.last n₁))) = 0)
    (hcard : ((range A.mark ∪ A.branchSet) ∩
      connectedComponent (A.mark (Fin.last n₁))).ncard = 3) :
    φ '' connectedComponent (A.mark (Fin.last n₁)) = connectedComponent (D.mark (Fin.last n)) ∧
      Surface.genus (φ '' connectedComponent (A.mark (Fin.last n₁))) = 0 ∧
      ((range D.mark ∪ D.branchSet) ∩
        φ '' connectedComponent (A.mark (Fin.last n₁))).ncard = 3 := by
  have hspec : ∀ {g n} (C : StableNodalCurve g n),
      specialPoints C.nodePairs C.mark = range C.mark ∪ C.branchSet := fun C =>
    congrArg (range C.mark ∪ ·) (Set.ext fun y => mem_branchSet_iff.symm)
  refine ⟨hlast ▸ image_connectedComponent_eq hφ hc _, ?_, ?_⟩
  · rw [← hg]
    exact (genus_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage _)).symm
  · rw [← hspec, inter_comm, ← image_inter_preimage, hS, ncard_image_of_injective _ hφ.injective,
      inter_comm, hspec, hcard]

/-- **Forgetting commutes with non-separating gluing.** -/
theorem forgetClass_glueNonsepMap (h : g' + 1 = g) (hs : 2 < 2 * g + n)
    (hs' : 2 < 2 * g' + (n + 2)) (x : StableNodalCurve.Moduli g' (n + 3)) :
    forgetClass hs (glueNonsepMap (n := n + 1) h (relabelMap g'
        (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) x)) =
      glueNonsepMap h (forgetClass hs' x) := by
  set τ : Equiv.Perm (Fin (n + 3)) :=
    Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) with hτ
  obtain ⟨A', rfl⟩ := exists_mk_eq x
  obtain ⟨A, hA⟩ := exists_isStabilisation hs' A'
  obtain ⟨A'', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A') τ
  obtain ⟨D', k₂, e', he', hm'⟩ := exists_presented_glueNonsepMap (n := n + 1) p₁ h
  obtain ⟨D, k₃, eD, heD, hmD⟩ := exists_presented_glueNonsepMap (isPresented_self A) h
  rw [k₁, k₂, forgetClass_eq hs' hA, k₃]
  refine forgetClass_eq hs ?_
  have t₁ : τ.symm (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.castSucc := by
    rw [Equiv.symm_apply_eq]
    exact (Fin.ext (by rw [hτ, cycleIcc_apply_val _ _ _ (Fin.lt_def.2 (by simp))]; simp)).symm
  have t₂ : τ.symm (Fin.last (n + 1 + 1)) = (Fin.last (n + 1)).castSucc := by
    rw [Equiv.symm_apply_eq]
    exact (Fin.ext (by rw [hτ, cycleIcc_apply_val _ _ _ (Fin.lt_def.2 (by simp))]; simp)).symm
  have t₃ : τ.symm (Fin.last n).castSucc.castSucc = Fin.last (n + 2) := by
    rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_last (Fin.le_last _)]
  have t₄ : ∀ j : Fin n, τ.symm j.castSucc.castSucc.castSucc = j.castSucc.castSucc.castSucc :=
    fun j => by rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_lt (Fin.lt_def.2 (by simp))]
  set φ : A'.carrier → D'.carrier := ⇑e'.toEquiv with hφdef
  have hφ : IsOpenEmbedding φ := (biholHomeomorph e').isOpenEmbedding
  have hc : IsClosed (range φ) := by
    rw [hφdef, e'.toEquiv.surjective.range_eq]; exact isClosed_univ
  have hlast : D'.mark (Fin.last n) = φ (A'.mark (Fin.last (n + 2))) :=
    (hm' _).trans (congrArg (φ ∘ A'.mark) t₃)
  have hmark : ∀ j : Fin n, D'.mark j.castSucc = φ (A'.mark j.castSucc.castSucc.castSucc) :=
    fun j => (hm' _).trans (congrArg (φ ∘ A'.mark) (t₄ j))
  have hnodes : D'.nodePairs = Sym2.map φ '' A'.nodePairs ∪
      {s(φ (A'.mark (Fin.last n).castSucc.castSucc),
        φ (A'.mark (Fin.last (n + 1)).castSucc))} := by
    rw [← he', t₁, t₂, image_union, image_singleton, Sym2.map_mk]
  have hS : φ ⁻¹' specialPoints D'.nodePairs D'.mark =
      specialPoints A'.nodePairs A'.mark := by
    ext y
    simp only [specialPoints, hnodes, mem_preimage, mem_union, mem_range, mem_ofPred_eq,
      mem_singleton_iff]
    constructor
    · rintro (⟨j, hj⟩ | ⟨_, ⟨w, hw, rfl⟩ | rfl, hy⟩)
      · rw [hm'] at hj
        exact Or.inl ⟨_, hφ.injective hj⟩
      · obtain ⟨a, ha, hay⟩ := Sym2.mem_map.1 hy
        exact Or.inr ⟨w, hw, hφ.injective hay ▸ ha⟩
      · rcases Sym2.mem_iff.1 hy with hy | hy <;> exact Or.inl ⟨_, (hφ.injective hy).symm⟩
    · rintro (⟨j, rfl⟩ | ⟨w, hw, hy⟩)
      · induction j using Fin.lastCases with
        | last => exact Or.inl ⟨_, hlast⟩
        | cast j =>
          induction j using Fin.lastCases with
          | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_right _ _⟩
          | cast j =>
            induction j using Fin.lastCases with
            | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩
            | cast j => exact Or.inl ⟨_, hmark j⟩
      · exact Or.inr ⟨_, Or.inl ⟨w, hw, rfl⟩, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
  obtain ⟨i, hi, hie, hi'⟩ := hA
  set k : D.carrier → D'.carrier := fun y => φ (i (eD.toEquiv.symm y)) with hk
  have hkd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k :=
    e'.mdifferentiable_toFun.comp (hi.comp eD.mdifferentiable_invFun)
  have hke : IsOpenEmbedding k := hφ.comp (hie.comp (biholHomeomorph eD).symm.isOpenEmbedding)
  have hkm : ∀ j, k (eD.toEquiv (A.mark j)) = φ (i (A.mark j)) := fun j =>
    congrArg (φ ∘ i) (eD.toEquiv.symm_apply_apply _)
  have hkN : Sym2.map k '' (Sym2.map eD.toEquiv '' A.nodePairs) =
      Sym2.map φ '' (Sym2.map i '' A.nodePairs) := by
    rw [← image_comp, ← image_comp]
    simp [hk, Sym2.map_map]
  rw [image_union, image_singleton, Sym2.map_mk] at heD
  rcases hi' with ⟨hsurj, hn, hmk⟩ | ⟨P, rfl, hg, hcard, hr, hn, hmk⟩
  · refine ⟨k, hkd, hke, Or.inl ⟨e'.toEquiv.surjective.comp
      (hsurj.comp eD.toEquiv.symm.surjective), ?_, fun j => ?_⟩⟩
    · rw [← heD, image_union, image_singleton, Sym2.map_mk, hkN, hkm, hkm, hnodes, ← hn, ← hmk,
        ← hmk]
    · rw [hmark, hmD, hkm, ← hmk]
  obtain ⟨hPc, hPg, hPcard⟩ := component_image hφ hc hlast hS hg hcard
  set K := connectedComponent (A'.mark (Fin.last (n + 2))) with hK
  have hmem : ∀ {y}, φ y ∈ φ '' K ↔ y ∈ K := hφ.injective.mem_set_image
  have htr : ∀ j, IsTrackedEnd (Sym2.map φ '' A'.nodePairs) (φ '' K) (φ (A'.mark j.castSucc))
      (φ (i (A.mark j))) := fun j =>
    (hmk j).imp (fun ⟨h₁, h₂⟩ => ⟨mt hmem.1 h₁, congrArg φ h₂⟩)
      fun ⟨h₁, p, hp, hz⟩ => ⟨hmem.2 h₁, φ p, hmem.2 hp, ⟨_, hz, Sym2.map_mk _ _ _⟩⟩
  -- one of the two ends stays
  obtain ⟨u, v, huv, huv', hv⟩ : ∃ u v : Fin (n + 2), A'.mark u.castSucc ≠ A'.mark v.castSucc ∧
      s(u, v) = s((Fin.last n).castSucc, Fin.last (n + 1)) ∧ A'.mark v.castSucc ∉ K := by
    have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
    have hne' := A'.injective_mark.ne ((Fin.castSucc_injective _).ne hne)
    by_cases hb : A'.mark (Fin.last (n + 1)).castSucc ∈ K
    · refine ⟨_, _, hne'.symm, Sym2.eq_swap, fun ha => ?_⟩
      have hall : ({A'.mark (Fin.last (n + 2)), A'.mark (Fin.last n).castSucc.castSucc,
          A'.mark (Fin.last (n + 1)).castSucc} : Set A'.carrier) =
            (range A'.mark ∪ A'.branchSet) ∩ K := by
        refine eq_of_subset_of_ncard_le ?_ (le_of_eq ?_)
          (((finite_range _).union (finite_branchSet _)).inter_of_left _)
        · rintro y (rfl | rfl | rfl)
          exacts [⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩, ⟨Or.inl ⟨_, rfl⟩, ha⟩,
            ⟨Or.inl ⟨_, rfl⟩, hb⟩]
        · rw [hcard, ncard_insert_of_notMem, ncard_pair hne']
          rintro (he | he) <;> exact (Fin.castSucc_lt_last _).ne (A'.injective_mark he).symm
      obtain ⟨hgen, hu⟩ := genus_eq_of_component_closed A' fun z hz y hy hyK => by
        rcases hall.superset ⟨Or.inr (mem_branchSet_iff.2 ⟨z, hz, hy⟩), hyK⟩ with rfl | rfl | rfl
        all_goals exact absurd (mem_branchSet_iff.2 ⟨z, hz, hy⟩) (mark_notMem_branchSet A' _)
      have hd : Disjoint (range A'.mark) A'.branchSet :=
        disjoint_left.2 fun y ⟨l, hl⟩ hy => mark_notMem_branchSet A' l (hl ▸ hy)
      rw [← hK] at hu hgen
      rw [hu, inter_univ, ncard_union_eq hd (finite_range _) (finite_branchSet _),
        ← range_branch_eq A', ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_range_of_injective A'.injective_mark,
        Nat.card_range_of_injective A'.injective_branch, Nat.card_prod, Nat.card_fin, Nat.card_fin,
        Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
      rw [hg] at hgen
      omega
    · exact ⟨_, _, hne', rfl, hb⟩
  have huvP : Sym2.map (fun j => φ (A'.mark j.castSucc)) s(u, v) =
      s(φ (A'.mark (Fin.last n).castSucc.castSucc), φ (A'.mark (Fin.last (n + 1)).castSucc)) :=
    huv' ▸ Sym2.map_mk _ _ _
  have huvD : Sym2.map (fun j => eD.toEquiv (A.mark j)) s(u, v) =
      s(eD.toEquiv (A.mark (Fin.last n).castSucc), eD.toEquiv (A.mark (Fin.last (n + 1)))) :=
    huv' ▸ Sym2.map_mk _ _ _
  rw [Sym2.map_mk] at huvP huvD
  refine isStabilisation_of_join k hkd hke hPc hPg hPcard ?_ (N := Sym2.map φ '' A'.nodePairs)
    (N₀ := Sym2.map eD.toEquiv '' A.nodePairs) (x₁ := φ (A'.mark u.castSucc))
    (x₂ := φ (A'.mark v.castSucc)) (y₁ := eD.toEquiv (A.mark u))
    (y₂ := eD.toEquiv (A.mark v)) ?_ ?_ ?_ ?_ ?_ (mt hmem.1 hv) ?_ fun j => ?_
  · rw [show range k = φ '' range i from by
      rw [hk, ← range_comp]
      exact eD.toEquiv.symm.surjective.range_comp (φ ∘ i), hr, image_compl_eq e'.toEquiv.bijective]
  · rw [hnodes, huvP]
  · rintro ⟨w, hw, he⟩
    refine mark_notMem_branchSet A' u.castSucc (mem_branchSet_iff.2 ⟨w, hw, ?_⟩)
    obtain ⟨a, ha, hau⟩ := Sym2.mem_map.1 (he.symm ▸ Sym2.mem_mk_left _ _ :
      φ (A'.mark u.castSucc) ∈ Sym2.map φ w)
    exact hφ.injective hau ▸ ha
  · rw [← heD, huvD]
  · rw [hkN, hn]
    simpa using image_stabilised (R := ∅) hφ.injective (P := K) (fun z hz => hz.elim)
  · rw [hkm]; exact htr u
  · rw [hkm]
    exact congrArg φ ((hmk v).resolve_right fun h => hv h.1).2
  · rw [hmark, hmD, hkm]
    exact htr _

/-- **Forgetting commutes with separating gluing**, for a point of the first curve. -/
theorem forgetClass_glueSepMap_left (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h'' : n₁ + 1 + n₂ = n + 1) (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (x : StableNodalCurve.Moduli g₁ (n₁ + 2)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    forgetClass hs (relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n))⁻¹
        (glueSepMap h h'' (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))) x,
          y))) = glueSepMap h h' (forgetClass hs₁ x, y) := by
  set σ : Equiv.Perm (Fin (n₁ + 2)) :=
    Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)) with hσ
  set c : Equiv.Perm (Fin (n + 1)) := Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n) with hcyc
  obtain ⟨A', rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨A, hA⟩ := exists_isStabilisation hs₁ A'
  obtain ⟨A'', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A') σ
  obtain ⟨G, k₂, p₂⟩ := exists_presented_glueSepMap p₁ (isPresented_self B) h h''
  obtain ⟨D', k₃, e', he', hm'⟩ := exists_presented_relabelMap p₂ c⁻¹
  obtain ⟨D, k₄, eD, heD, hmD⟩ :=
    exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  rw [k₁, k₂, k₃, forgetClass_eq hs₁ hA, k₄]
  refine forgetClass_eq hs ?_
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm, hσ, Equiv.symm_swap] at hm'
  rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right] at he'
  set φ : A'.carrier → D'.carrier := fun y => e'.toEquiv (Sum.inl y) with hφdef
  set χ : B.carrier → D'.carrier := fun y => e'.toEquiv (Sum.inr y) with hχdef
  have hφ : IsOpenEmbedding φ := (biholHomeomorph e').isOpenEmbedding.comp IsOpenEmbedding.inl
  have hχ : IsOpenEmbedding χ := (biholHomeomorph e').isOpenEmbedding.comp IsOpenEmbedding.inr
  have hdisj : ∀ a b, φ a ≠ χ b := fun a b he => Sum.inl_ne_inr (e'.toEquiv.injective he)
  have hc : IsClosed (range φ) :=
    (range_comp e'.toEquiv (Sum.inl : A'.carrier → A'.carrier ⊕ B.carrier)).symm ▸
      (biholHomeomorph e').isClosedMap _ isClosed_range_inl
  have hlast : D'.mark (Fin.last n) = φ (A'.mark (Fin.last (n₁ + 1))) := by
    rw [hm', hcyc, Fin.cycleIcc_of_last (Fin.le_last _),
      show finSumFinEquiv.symm (Fin.cast h''.symm (⟨n₁, by omega⟩ : Fin (n + 1))) =
        Sum.inl (Fin.last n₁) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
    simp [hφdef]
  have hmark : ∀ j : Fin n, D'.mark j.castSucc = Sum.elim (fun a => φ (A'.mark a.castSucc.castSucc))
      (fun b => χ (B.mark b.castSucc)) (finSumFinEquiv.symm (Fin.cast h'.symm j)) := fun j => by
    obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
    have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n)
      (Fin.cast h' j).castSucc (Fin.castSucc_lt_last _)
    rw [← hcyc] at hv
    rw [hm']
    induction j using Fin.addCases with
    | left a =>
      rw [show finSumFinEquiv.symm (Fin.cast h''.symm (c (Fin.cast h'
          (Fin.castAdd n₂ a)).castSucc)) = Sum.inl a.castSucc by
        rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega]
      simp only [Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
    | right b =>
      rw [show finSumFinEquiv.symm (Fin.cast h''.symm (c (Fin.cast h'
          (Fin.natAdd n₁ b)).castSucc)) = Sum.inr b by
        rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega]
      simp [hχdef]
  have hnodes : D'.nodePairs = Sym2.map φ '' A'.nodePairs ∪ Sym2.map χ '' B.nodePairs ∪
      {s(φ (A'.mark (Fin.last n₁).castSucc), χ (B.mark (Fin.last n₂)))} := by
    rw [← he']
    simp only [image_union, image_singleton, ← image_comp, comp_def, Sym2.map_map, Sym2.map_mk,
      hφdef, hχdef]
  have hS : φ ⁻¹' specialPoints D'.nodePairs D'.mark =
      specialPoints A'.nodePairs A'.mark := by
    ext z
    simp only [specialPoints, hnodes, mem_preimage, mem_union, mem_range, mem_ofPred_eq,
      mem_singleton_iff]
    constructor
    · rintro (⟨j, hj⟩ | ⟨_, (⟨w, hw, rfl⟩ | ⟨w, -, rfl⟩) | rfl, hy⟩)
      · induction j using Fin.lastCases with
        | last => exact Or.inl ⟨_, hφ.injective (hlast.symm.trans hj)⟩
        | cast j =>
          rw [hmark] at hj
          rcases hl : finSumFinEquiv.symm (Fin.cast h'.symm j) with a | b <;> rw [hl] at hj
          exacts [Or.inl ⟨_, hφ.injective hj⟩, absurd hj.symm (hdisj _ _)]
      · obtain ⟨a, ha, hay⟩ := Sym2.mem_map.1 hy
        exact Or.inr ⟨w, hw, hφ.injective hay ▸ ha⟩
      · obtain ⟨a, -, hay⟩ := Sym2.mem_map.1 hy
        exact absurd hay.symm (hdisj _ _)
      · rcases Sym2.mem_iff.1 hy with hy | hy
        exacts [Or.inl ⟨_, (hφ.injective hy).symm⟩, absurd hy (hdisj _ _)]
    · rintro (⟨j, rfl⟩ | ⟨w, hw, hy⟩)
      · induction j using Fin.lastCases with
        | last => exact Or.inl ⟨_, hlast⟩
        | cast j =>
          induction j using Fin.lastCases with
          | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩
          | cast a =>
            refine Or.inl ⟨(Fin.cast h' (Fin.castAdd n₂ a)).castSucc, ?_⟩
            simp [hmark]
      · exact Or.inr ⟨_, Or.inl (Or.inl ⟨w, hw, rfl⟩), Sym2.mem_map.2 ⟨z, hy, rfl⟩⟩
  obtain ⟨i, hi, hie, hi'⟩ := hA
  set k : D.carrier → D'.carrier := fun w => e'.toEquiv (Sum.map i id (eD.toEquiv.symm w)) with hk
  have hkd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k := by
    have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : A'.carrier → A'.carrier ⊕ B.carrier) :=
      (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
    exact e'.mdifferentiable_toFun.comp ((mdifferentiable_sumElim (hl.comp hi)
      ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero)).comp eD.mdifferentiable_invFun)
  have hke : IsOpenEmbedding k := (biholHomeomorph e').isOpenEmbedding.comp
    ((IsOpenEmbedding.of_continuous_injective_isOpenMap (hie.continuous.sumMap continuous_id)
      (hie.injective.sumMap injective_id) (hie.isOpenMap.sumMap IsOpenMap.id)).comp
        (biholHomeomorph eD).symm.isOpenEmbedding)
  have hkl : ∀ a, k (eD.toEquiv (Sum.inl a)) = φ (i a) := fun a =>
    congrArg (fun q => e'.toEquiv (Sum.map i id q)) (eD.toEquiv.symm_apply_apply _)
  have hkr : ∀ b, k (eD.toEquiv (Sum.inr b)) = χ b := fun b =>
    congrArg (fun q => e'.toEquiv (Sum.map i id q)) (eD.toEquiv.symm_apply_apply _)
  have hkN : Sym2.map k '' (Sym2.map eD.toEquiv '' (Sym2.map Sum.inl '' A.nodePairs ∪
      Sym2.map Sum.inr '' B.nodePairs)) =
        Sym2.map φ '' (Sym2.map i '' A.nodePairs) ∪ Sym2.map χ '' B.nodePairs := by
    simp only [image_union, ← image_comp, comp_def, Sym2.map_map, hkl, hkr]
  rw [image_union, image_singleton, Sym2.map_mk] at heD
  rcases hi' with ⟨hsurj, hn, hmk⟩ | ⟨P, rfl, hg, hcard, hr, hn, hmk⟩
  · refine ⟨k, hkd, hke, Or.inl ⟨e'.toEquiv.surjective.comp
      ((hsurj.sumMap surjective_id).comp eD.toEquiv.symm.surjective), ?_, fun j => ?_⟩⟩
    · rw [← heD, image_union, image_singleton, Sym2.map_mk, hkN, hkl, hkr, hnodes, ← hn, ← hmk]
    · rw [hmark, hmD]
      dsimp only
      rcases finSumFinEquiv.symm (Fin.cast h'.symm j) with a | b
      exacts [(congrArg φ (hmk _)).trans (hkl _).symm, (hkr _).symm]
  obtain ⟨hPc, hPg, hPcard⟩ := component_image hφ hc hlast hS hg hcard
  set K := connectedComponent (A'.mark (Fin.last (n₁ + 1))) with hK
  have hmem : ∀ {z}, φ z ∈ φ '' K ↔ z ∈ K := hφ.injective.mem_set_image
  have hχK : ∀ b, χ b ∉ φ '' K := fun b ⟨a, _, ha⟩ => hdisj a b ha
  have htr : ∀ j, IsTrackedEnd (Sym2.map φ '' A'.nodePairs ∪ Sym2.map χ '' B.nodePairs) (φ '' K)
      (φ (A'.mark j.castSucc)) (φ (i (A.mark j))) := fun j =>
    (hmk j).imp (fun ⟨h₁, h₂⟩ => ⟨mt hmem.1 h₁, congrArg φ h₂⟩)
      fun ⟨h₁, p, hp, hz⟩ => ⟨hmem.2 h₁, φ p, hmem.2 hp, Or.inl ⟨_, hz, Sym2.map_mk _ _ _⟩⟩
  refine isStabilisation_of_join k hkd hke hPc hPg hPcard ?_
    (N := Sym2.map φ '' A'.nodePairs ∪ Sym2.map χ '' B.nodePairs)
    (N₀ := Sym2.map eD.toEquiv '' (Sym2.map Sum.inl '' A.nodePairs ∪
      Sym2.map Sum.inr '' B.nodePairs))
    (y₁ := eD.toEquiv (Sum.inl (A.mark (Fin.last n₁))))
    (y₂ := eD.toEquiv (Sum.inr (B.mark (Fin.last n₂)))) hnodes ?_ heD.symm ?_ ?_ (hχK _) (hkr _)
    fun j => ?_
  · ext w
    obtain ⟨w, rfl⟩ := e'.toEquiv.surjective w
    rcases w with a | b
    · refine ⟨?_, fun ha => ?_⟩
      · rintro ⟨q, hq⟩
        obtain ⟨q | q, rfl⟩ := eD.toEquiv.surjective q
        · rw [hkl] at hq
          exact fun ha => (Set.ext_iff.1 hr a).1 ⟨q, hφ.injective hq⟩ (hmem.1 ha)
        · rw [hkr] at hq
          exact absurd hq.symm (hdisj _ _)
      · obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hr a).2 fun h => ha (hmem.2 h)
        exact ⟨_, hkl q⟩
    · exact ⟨fun _ => hχK b, fun _ => ⟨_, hkr b⟩⟩
  · rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · obtain ⟨a, -, hau⟩ := Sym2.mem_map.1 (he.symm ▸ Sym2.mem_mk_right _ _ :
        χ (B.mark (Fin.last n₂)) ∈ Sym2.map φ w)
      exact hdisj _ _ hau
    · obtain ⟨a, -, hau⟩ := Sym2.mem_map.1 (he.symm ▸ Sym2.mem_mk_left _ _ :
        φ (A'.mark (Fin.last n₁).castSucc) ∈ Sym2.map χ w)
      exact hdisj _ _ hau.symm
  · rw [hkN, hn]
    exact image_stabilised hφ.injective fun z hz p hp => by
      obtain ⟨w, -, rfl⟩ := hz
      obtain ⟨b, -, rfl⟩ := Sym2.mem_map.1 hp
      exact hχK b
  · rw [hkl]; exact htr _
  · rw [hmark, hmD]
    dsimp only
    rcases finSumFinEquiv.symm (Fin.cast h'.symm j) with a | b
    · simp only [Sum.elim_inl, hkl]; exact htr _
    · simp only [Sum.elim_inr, hkr]; exact Or.inl ⟨hχK _, rfl⟩

/-- **Forgetting commutes with separating gluing**, for a point of the second curve. -/
theorem forgetClass_glueSepMap_right (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h'' : n₁ + (n₂ + 1) = n + 1) (hs : 2 < 2 * g + n) (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 2)) :
    forgetClass hs (glueSepMap h h''
        (x, relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) y)) =
      glueSepMap h h' (x, forgetClass hs₂ y) := by
  have hc : g₂ + g₁ = g := (Nat.add_comm _ _).trans h
  set c : Equiv.Perm (Fin (n + 1)) := Fin.cycleIcc ⟨n₂, by omega⟩ (Fin.last n) with hcyc
  set π : Equiv.Perm (Fin n) :=
    (finSumFinEquiv.trans (finCongr (show n₂ + n₁ = n by omega))).symm.trans
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr h'))) with hπ
  have key : (finSumFinEquiv.trans (finCongr (show n₂ + 1 + n₁ = n + 1 by omega))).symm.trans
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr h''))) * c = extendPerm π := by
    refine Equiv.ext fun j => ?_
    induction j using Fin.lastCases with
    | last =>
      rw [extendPerm_last, Equiv.Perm.mul_apply, hcyc, Fin.cycleIcc_of_last (Fin.le_last _)]
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
      rw [finSumFinEquiv_symm_of_lt (show _ < n₂ + 1 by simp)]
      exact Fin.ext (by simp; omega)
    | cast j =>
      rw [extendPerm_castSucc, Equiv.Perm.mul_apply]
      have hv := cycleIcc_apply_val (⟨n₂, by omega⟩ : Fin (n + 1)) (Fin.last n) j.castSucc
        (Fin.castSucc_lt_last _)
      rw [← hcyc] at hv
      simp only [Fin.val_castSucc] at hv
      simp only [hπ, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
      by_cases hj : (j : ℕ) < n₂
      · rw [if_pos hj] at hv
        rw [finSumFinEquiv_symm_of_lt (show _ < n₂ + 1 by simp [hv]; omega),
          finSumFinEquiv_symm_of_lt (show _ < n₂ by simpa using hj)]
        exact Fin.ext (by simp [hv])
      · rw [if_neg hj] at hv
        rw [finSumFinEquiv_symm_of_le (show n₂ + 1 ≤ _ by simp [hv]; omega),
          finSumFinEquiv_symm_of_le (show n₂ ≤ _ by simpa using hj)]
        exact Fin.ext (by simp [hv])
  rw [glueSepMap_comm h h'' hc (by omega : n₂ + 1 + n₁ = n + 1),
    eq_mul_inv_of_mul_eq key, relabelMap_mul, forgetClass_relabelMap_extendPerm,
    forgetClass_glueSepMap_left hc (by omega) (by omega) hs hs₂,
    glueSepMap_comm h h' hc (by omega : n₂ + n₁ = n)]

variable (M : ModuliIntersectionData.{1}) (hM : M.IsDeligneMumford)
include hM

/-- **Forgetting the new point of the first curve.** -/
theorem forget_comp_glueSepLeft (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) :
    (M.forget hs).comp (glueSepLeft M h h') =
      (M.glueSep h h').hom.comp ((M.forget hs₁).prodMap (ContinuousMap.id _)) := by
  obtain ⟨e, hr, hg, -, hf, -⟩ := exists_moduliHomeomorph hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => (e g n).injective ?_
  show e g n (M.forget hs (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
    (n := n + 1) h (by omega) (M.relabel _ x, y)))) = e g n (M.glueSep h h' (M.forget hs₁ x, y))
  rw [hf, hr, hg, hr, hg, hf]
  exact forgetClass_glueSepMap_left h h' (by omega) hs hs₁ _ _

/-- **Forgetting the new point of the second curve.** -/
theorem forget_comp_glueSepRight (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    (M.forget hs).comp (glueSepRight M h h') =
      (M.glueSep h h').hom.comp ((ContinuousMap.id _).prodMap (M.forget hs₂)) := by
  obtain ⟨e, hr, hg, -, hf, -⟩ := exists_moduliHomeomorph hM
  refine ContinuousMap.ext fun ⟨x, y⟩ => (e g n).injective ?_
  show e g n (M.forget hs (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1)
    (n := n + 1) h (by omega) (x, M.relabel _ y))) = e g n (M.glueSep h h' (x, M.forget hs₂ y))
  rw [hf, hg, hr, hg, hf]
  exact forgetClass_glueSepMap_right h h' (by omega) hs hs₂ _ _

/-- **Forgetting the new point beside a non-separating node.** -/
theorem forget_comp_glueNonsepNew (h : g' + 1 = g) (hs : 2 < 2 * g + n)
    (hs' : 2 < 2 * g' + (n + 2)) :
    (M.forget hs).comp (glueNonsepNew M h) =
      (M.glueNonsep (n := n) h).hom.comp (M.forget hs') := by
  obtain ⟨e, hr, -, hn, hf, -⟩ := exists_moduliHomeomorph hM
  refine ContinuousMap.ext fun x => (e g n).injective ?_
  show e g n (M.forget hs (M.glueNonsep (g' := g') (n := n + 1) h (M.relabel _ x))) =
    e g n (M.glueNonsep h (M.forget hs' x))
  rw [hf, hn, hr, hn, hf]
  exact forgetClass_glueNonsepMap h hs hs' _

end StableMappingClass.Recon
