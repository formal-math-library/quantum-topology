import Canon.NumberTheory.PAdicHodge.TateSen.Inflation
import Mathlib.NumberTheory.Padics.RingHoms

open TateSen

namespace TateSen.InflationSanity

section General

variable {G₀ A Λ : Type*} [Group G₀] [CommRing A] [CommRing Λ] [Algebra A Λ]
  [MulSemiringAction G₀ Λ]

/-- Functoriality: the map of the identity pair is the identity of `H¹(G, M)`.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem continuousH1_map_id {G M : Type*} [Group G] [TopologicalSpace G] [Group M]
    [TopologicalSpace M] [MulDistribMulAction G M] (c : groupCohomology.ContinuousH1 G M) :
    groupCohomology.ContinuousH1.map (MonoidHom.id G) continuous_id (MonoidHom.id M) continuous_id
      (fun _ _ => rfl) c = c :=
  Quotient.inductionOn c fun _ => rfl

/-- The map of a compatible pair sends the base point to the base point.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem continuousH1_map_one {G G' M M' : Type*} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] [Group M] [TopologicalSpace M] [MulDistribMulAction G M] [Group M']
    [TopologicalSpace M'] [MulDistribMulAction G' M'] (φ : G' →* G) (hφ : Continuous φ)
    (f : M →* M') (hf : Continuous f) (hc : ∀ g m, f (φ g • m) = g • f m) :
    groupCohomology.ContinuousH1.map φ hφ f hf hc 1 = 1 :=
  Quotient.sound ⟨1, fun σ => show (1 : M') = 1⁻¹ * f 1 * σ • (1 : M') by
    rw [map_one, inv_one, one_mul, one_mul, smul_one]⟩

/-- The induced action of `G₀/H` is the action of any representative.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem quotientAction_mk_smul (H : Subgroup G₀) [H.Normal] (S : Subalgebra A Λ)
    (hfix : ∀ x ∈ S, ∀ h ∈ H, h • x = x) (hstab : ∀ g : G₀, ∀ x ∈ S, g • x ∈ S) (g : G₀)
    (x : S) : letI := quotientAction H S hfix hstab
    (((g : G₀ ⧸ H) • x : S) : Λ) = g • (x : Λ) :=
  rfl

omit [MulSemiringAction G₀ Λ] in
/-- When the `Λ_{H,n}`, `n ≥ n(H)`, increase, `Λ_{H,∞}` is their union.
Catalogue: nt-con-decompletion-h-2. -/
theorem mem_decompletion_iff (T : NormalizedTraces G₀ A Λ) (H : Subgroup G₀)
    (hmono : ∀ n m, T.threshold H ≤ n → n ≤ m → T.level H n ≤ T.level H m) (x : Λ) :
    x ∈ T.decompletion H ↔ ∃ n ≥ T.threshold H, x ∈ T.level H n := by
  have hdir : Directed (· ≤ ·) fun k => T.level H (T.threshold H + k) :=
    Monotone.directed_le fun a b hab => hmono _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left hab _)
  rw [NormalizedTraces.decompletion, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hdir,
    Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, Nat.le_add_right _ _, hk⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨n - T.threshold H, by rwa [Nat.add_sub_of_le hn]⟩

variable [TopologicalSpace G₀] [TopologicalSpace Λ] {adm : Subgroup G₀ → Prop}
  (T : NormalizedTraces G₀ A Λ) (hL : T.LevelLaws adm)

/-- In `H¹(Γ̃_H, GL_d(Λ_{H,∞}))` a class at level `n` equals its transition to any level `m ≥ n`.
Catalogue: nt-not-notation-h-1-h-gl-d-h. -/
theorem h1Decompletion_mk_eq_mk (H : Subgroup G₀) [H.Normal] (hH : adm H) (d : ℕ) {n m : ℕ}
    (hn : T.threshold H ≤ n) (hnm : n ≤ m) (c : T.LevelH1 hL H hH n hn d) :
    (Quot.mk _ ⟨⟨n, hn⟩, c⟩ : T.H1Decompletion hL H hH d) =
      Quot.mk _ ⟨⟨m, hn.trans hnm⟩, T.levelMap hL hH hH (hn.trans hnm) hn (MonoidHom.id _)
        continuous_id (fun _ => rfl) (hL.mono H hH n m hn hnm) d c⟩ :=
  Quot.sound ⟨hnm, rfl⟩

/-- Compatibility `i_{H'} = i_H ∘ i_{H,H'}` for `H ⊆ H'`.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem inflationMap_inflationTransition {H H' : Subgroup G₀} [H.Normal] [H'.Normal] (hH : adm H)
    (hH' : adm H') (hle : H ≤ H') (d : ℕ) (x : T.H1Decompletion hL H' hH' d) :
    T.inflationMap hL H hH d (T.inflationTransition hL hH hH' hle d x) =
      T.inflationMap hL H' hH' d x := by
  revert x
  refine Quot.ind fun y => ?_
  obtain ⟨⟨n, hn⟩, c⟩ := y
  revert c
  exact Quotient.ind fun _ => rfl

/-- In the colimit over pairs `(i, n)` a class at `(j, n)` equals its transition to `(i, m)` for
`i ≤ j`, `n ≤ m`: the colimit identifies across subgroups as well as levels.
Catalogue: nt-con-the-inflation-map-ig. -/
theorem levelColimit_mk_eq_mk {I : Type*} [Preorder I] (ι : I → Subgroup G₀)
    (hN : ∀ i, (ι i).Normal) (hι : ∀ i, adm (ι i)) (hmono : Monotone ι) (d : ℕ) {i j : I}
    (hij : i ≤ j) {n m : ℕ} (hn : T.threshold (ι j) ≤ n) (hm : T.threshold (ι i) ≤ m) (hnm : n ≤ m)
    (hS : T.level (ι j) n ≤ T.level (ι i) m) (c : haveI := hN j; T.LevelH1 hL (ι j) (hι j) n hn d) :
    (Quot.mk _ ⟨⟨(j, n), hn⟩, c⟩ : T.LevelColimit hL ι hN hι hmono d) =
      Quot.mk _ ⟨⟨(i, m), hm⟩, haveI := hN i; haveI := hN j
        T.levelMap hL (hι i) (hι j) hm hn (QuotientGroup.map _ _ (MonoidHom.id G₀) (hmono hij))
          ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk)
          (fun _ => rfl) hS d c⟩ :=
  Quot.sound ⟨hij, hnm, hS, rfl⟩

/-- If the only open subgroup of `G₀` is `G₀`, every class of `colim_G H¹(Γ̃_H, GL_d(Λ_{H,∞}))` is
represented at `G = G₀`: the colimit runs over open subgroups only.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem h1DecompletionLimit_exists_rep_top (H₀ : Subgroup G₀) [H₀.Normal] (d : ℕ)
    (hopen : ∀ G : Subgroup G₀, IsOpen (G : Set G₀) → G = ⊤) (x : T.H1DecompletionLimit hL H₀ d) :
    ∃ y, Quot.mk _ y = x ∧ y.1.1.1.1 = ⊤ := by
  revert x
  exact Quot.ind fun y => ⟨y, rfl, hopen _ y.1.1.1.2.1⟩

/-- On the classes coming from `G`, the comparison map is `i_H`, `H = G ∩ H₀`.
Catalogue: nt-con-the-colimit-comparison-map-colim-g-h-1-h-gl-d-h-h-1-g0-gl-d. -/
theorem colimitComparison_mk (H₀ : Subgroup G₀) [H₀.Normal] (d : ℕ)
    (G : {G : Subgroup G₀ // IsOpen (G : Set G₀) ∧ G.Normal ∧ adm (G ⊓ H₀)}) {n : ℕ}
    (hn : T.threshold (G.1 ⊓ H₀) ≤ n)
    (c : haveI := G.2.2.1; T.LevelH1 hL (G.1 ⊓ H₀) G.2.2.2 n hn d) :
    T.colimitComparison hL H₀ d (Quot.mk _ ⟨⟨(G, n), hn⟩, c⟩) =
      haveI := G.2.2.1; T.inflationMap hL (G.1 ⊓ H₀) G.2.2.2 d (Quot.mk _ ⟨⟨n, hn⟩, c⟩) :=
  rfl

/-- `GL_0` is trivial, so each `H¹(Γ̃_H, GL_0(Λ_{H,n}))` is a point. -/
theorem levelH1_subsingleton_zero (H : Subgroup G₀) [H.Normal] (hH : adm H) {n : ℕ}
    (hn : T.threshold H ≤ n) : Subsingleton (T.LevelH1 hL H hH n hn 0) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h z => ?_
  induction b using Quotient.inductionOn with | h z' => ?_
  refine congrArg (Quotient.mk _) ?_
  cases z; cases z'
  simp only [groupCohomology.ContinuousCocycle₁.mk.injEq]
  funext g
  exact Units.ext (Subsingleton.elim _ _)

/-- Degenerate case `d = 0`: `H¹(Γ̃_H, GL_0(Λ_{H,∞}))` is a point.
Catalogue: nt-not-notation-h-1-h-gl-d-h. -/
theorem h1Decompletion_subsingleton_zero (H : Subgroup G₀) [H.Normal] (hH : adm H) :
    Subsingleton (T.H1Decompletion hL H hH 0) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  obtain ⟨⟨n, hn⟩, c⟩ := a
  obtain ⟨⟨m, hm⟩, c'⟩ := b
  rw [h1Decompletion_mk_eq_mk T hL H hH 0 hn (le_max_left n m) c,
    h1Decompletion_mk_eq_mk T hL H hH 0 hm (le_max_right n m) c']
  congr 2
  exact (levelH1_subsingleton_zero T hL H hH _).elim _ _

/-- The inductive system, identity: `i_{H,H} = id`.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem inflationTransition_self (H : Subgroup G₀) [H.Normal] (hH : adm H) (d : ℕ)
    (x : T.H1Decompletion hL H hH d) : T.inflationTransition hL hH hH le_rfl d x = x := by
  induction x using Quot.ind with | mk a => ?_
  obtain ⟨⟨n, hn⟩, c⟩ := a
  refine (Quot.sound ⟨le_max_left _ _, ?_⟩).symm
  induction c using Quotient.inductionOn with | h z => ?_
  refine congrArg (Quotient.mk _) ?_
  cases z
  simp only [groupCohomology.ContinuousCocycle₁.mk.injEq]
  funext q
  induction q using QuotientGroup.induction_on with | H g => rfl

/-- The inductive system, transitivity: `i_{H,H'} ∘ i_{H',H''} = i_{H,H''}` for `H ⊆ H' ⊆ H''`.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem inflationTransition_trans {H H' H'' : Subgroup G₀} [H.Normal] [H'.Normal] [H''.Normal]
    (hH : adm H) (hH' : adm H') (hH'' : adm H'') (h₁ : H ≤ H') (h₂ : H' ≤ H'') (d : ℕ)
    (x : T.H1Decompletion hL H'' hH'' d) :
    T.inflationTransition hL hH hH' h₁ d (T.inflationTransition hL hH' hH'' h₂ d x) =
      T.inflationTransition hL hH hH'' (h₁.trans h₂) d x := by
  induction x using Quot.ind with | mk a => ?_
  obtain ⟨⟨n, hn⟩, c⟩ := a
  refine (Quot.sound ⟨max_le_max (le_max_left _ _) le_rfl, ?_⟩).symm
  induction c using Quotient.inductionOn with | h z => ?_
  refine congrArg (Quotient.mk _) ?_
  cases z
  simp only [groupCohomology.ContinuousCocycle₁.mk.injEq]
  funext q
  induction q using QuotientGroup.induction_on with | H g => rfl

/-- The insertions into `colim_G` commute with the transitions: `of G ∘ i_{H,H'} = of G'` for
`G ⊆ G'`, `H = G ∩ H₀`, `H' = G' ∩ H₀`.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem h1DecompletionLimit_of_inflationTransition (H₀ : Subgroup G₀) [H₀.Normal] (d : ℕ)
    (G G' : {G : Subgroup G₀ // IsOpen (G : Set G₀) ∧ G.Normal ∧ adm (G ⊓ H₀)}) (hle : G ≤ G')
    (x : haveI := G'.2.2.1; T.H1Decompletion hL (G'.1 ⊓ H₀) G'.2.2.2 d) :
    haveI := G.2.2.1; haveI := G'.2.2.1
    (NormalizedTraces.LevelColimit.of T hL _ _ _ _ d G
        (T.inflationTransition hL G.2.2.2 G'.2.2.2 (inf_le_inf_right H₀ hle) d x) :
        T.H1DecompletionLimit hL H₀ d) =
      NormalizedTraces.LevelColimit.of T hL _ _ _ _ d G' x := by
  have := G.2.2.1; have := G'.2.2.1
  induction x using Quot.ind with | mk a => ?_
  obtain ⟨⟨n, hn⟩, c⟩ := a
  exact (Quot.sound ⟨hle, le_max_left _ _, _, rfl⟩).symm

/-- The comparison map restricted along the insertion at `G` is `i_H`, `H = G ∩ H₀`.
Catalogue: nt-con-the-colimit-comparison-map-colim-g-h-1-h-gl-d-h-h-1-g0-gl-d. -/
theorem colimitComparison_of (H₀ : Subgroup G₀) [H₀.Normal] (d : ℕ)
    (G : {G : Subgroup G₀ // IsOpen (G : Set G₀) ∧ G.Normal ∧ adm (G ⊓ H₀)})
    (x : haveI := G.2.2.1; T.H1Decompletion hL (G.1 ⊓ H₀) G.2.2.2 d) :
    haveI := G.2.2.1
    T.colimitComparison hL H₀ d (NormalizedTraces.LevelColimit.of T hL _ _ _ _ d G x) =
      T.inflationMap hL (G.1 ⊓ H₀) G.2.2.2 d x := by
  have := G.2.2.1
  induction x using Quot.ind with | mk a => ?_
  rfl

/-- The insertions are jointly surjective: every element of `colim_G` comes from some `G`.
Catalogue: nt-con-inductive-system-of-inflation-maps-ih-h-and-the-limiting-map. -/
theorem h1DecompletionLimit_exists_of (H₀ : Subgroup G₀) [H₀.Normal] (d : ℕ)
    (x : T.H1DecompletionLimit hL H₀ d) :
    ∃ (G : {G : Subgroup G₀ // IsOpen (G : Set G₀) ∧ G.Normal ∧ adm (G ⊓ H₀)})
      (y : haveI := G.2.2.1; T.H1Decompletion hL (G.1 ⊓ H₀) G.2.2.2 d),
      (NormalizedTraces.LevelColimit.of T hL _ _ _ _ d G y : T.H1DecompletionLimit hL H₀ d) =
        x := by
  induction x using Quot.ind with | mk a => ?_
  obtain ⟨⟨⟨G, n⟩, hn⟩, c⟩ := a
  exact ⟨G, Quot.mk _ ⟨⟨n, hn⟩, c⟩, rfl⟩

/-- Degenerate case `d = 0`: over a down-directed index the colimit `colim_i colim_n` is a point
(without directedness two incomparable indices give two points).
Catalogue: nt-con-the-inflation-map-ig. -/
theorem levelColimit_subsingleton_zero {I : Type*} [Preorder I] [IsDirected I (· ≥ ·)]
    (ι : I → Subgroup G₀) (hN : ∀ i, (ι i).Normal) (hι : ∀ i, adm (ι i)) (hmono : Monotone ι) :
    Subsingleton (T.LevelColimit hL ι hN hι hmono 0) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  obtain ⟨⟨⟨i, n⟩, hn⟩, c⟩ := a
  obtain ⟨⟨⟨j, m⟩, hm⟩, c'⟩ := b
  obtain ⟨k, hki, hkj⟩ := directed_of (· ≥ ·) i j
  obtain ⟨N, hnN, hmN, hkN⟩ : ∃ N, n ≤ N ∧ m ≤ N ∧ T.threshold (ι k) ≤ N :=
    ⟨max (max n m) (T.threshold (ι k)), (le_max_left n m).trans (le_max_left _ _),
      (le_max_right n m).trans (le_max_left _ _), le_max_right _ _⟩
  have hS : ∀ (l : I) (p : ℕ), T.threshold (ι l) ≤ p → p ≤ N → k ≤ l →
      T.level (ι l) p ≤ T.level (ι k) N := fun l p hp hpN hkl =>
    (hL.mono _ (hι l) p N hp hpN).trans
      (hL.anti _ _ (hι k) (hι l) (hmono hkl) N hkN (hp.trans hpN))
  rw [levelColimit_mk_eq_mk T hL ι hN hι hmono 0 hki hn hkN hnN (hS i n hn hnN hki) c,
    levelColimit_mk_eq_mk T hL ι hN hι hmono 0 hkj hm hkN hmN (hS j m hm hmN hkj) c']
  congr 2
  have := hN k
  exact (levelH1_subsingleton_zero T hL (ι k) (hι k) hkN).elim _ _

/-- Degenerate case `d = 0`: `colim_G H¹(Γ̃_H, GL_0(Λ_{H,∞}))` is a point when admissibility is
closed under `⊓` (as for the source's open normal subgroups), so the comparison map is constant.
Catalogue: nt-con-the-colimit-comparison-map-colim-g-h-1-h-gl-d-h-h-1-g0-gl-d. -/
theorem h1DecompletionLimit_subsingleton_zero (H₀ : Subgroup G₀) [H₀.Normal]
    (hadm : ∀ H₁ H₂, adm H₁ → adm H₂ → adm (H₁ ⊓ H₂)) :
    Subsingleton (T.H1DecompletionLimit hL H₀ 0) := by
  have : IsDirected {G : Subgroup G₀ // IsOpen (G : Set G₀) ∧ G.Normal ∧ adm (G ⊓ H₀)}
      (· ≥ ·) := ⟨fun G G' => by
    have := G.2.2.1; have := G'.2.2.1
    refine ⟨⟨G.1 ⊓ G'.1, G.2.1.inter G'.2.1, inferInstance, ?_⟩,
      show G.1 ⊓ G'.1 ≤ G.1 from inf_le_left, show G.1 ⊓ G'.1 ≤ G'.1 from inf_le_right⟩
    rw [inf_inf_distrib_right]
    exact hadm _ _ G.2.2.2 G'.2.2.2⟩
  exact levelColimit_subsingleton_zero T hL _ _ _ _

end General

section Swap

/-- The group `Aut_ℤ(ℤ × ℤ)`, acting on `ℤ × ℤ`. -/
abbrev AutZZ : Type := (ℤ × ℤ) ≃ₐ[ℤ] (ℤ × ℤ)

/-- The swap `(a, b) ↦ (b, a)`. -/
def swap : AutZZ := AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ => rfl

/-- `G₀/{1}` acts on `ℤ × ℤ` through `G₀`: the swap sends `(1, 0)` to `(0, 1)`.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem quotientAction_swap :
    letI := quotientAction (⊥ : Subgroup AutZZ) (⊤ : Subalgebra ℤ (ℤ × ℤ))
      (fun x _ h hh => by rw [Subgroup.mem_bot.mp hh, one_smul]) (fun _ _ _ => Algebra.mem_top)
    ((((swap : AutZZ) : AutZZ ⧸ (⊥ : Subgroup AutZZ)) •
      (⟨(1, 0), Algebra.mem_top⟩ : (⊤ : Subalgebra ℤ (ℤ × ℤ))) : (⊤ : Subalgebra ℤ (ℤ × ℤ))) :
        ℤ × ℤ) = (0, 1) :=
  rfl

/-- `Λ_{H,n} = ℤ × ℤ` for all `H`, `n`. -/
def T₁ : NormalizedTraces AutZZ ℤ (ℤ × ℤ) := ⟨1, fun _ => 0, fun _ _ => ⊤, fun _ _ x => x⟩

/-- Levels not fixed by `H` violate `LevelLaws`: `Λ_{G₀,0} = ℤ × ℤ ⊄ (ℤ × ℤ)^{G₀}`.
Catalogue: nt-con-decompletion-h-2. -/
theorem not_levelLaws_of_not_fixed : ¬ T₁.LevelLaws (· = ⊤) := fun h => by
  have := h.fixed ⊤ rfl 0 le_rfl (1, 0) Algebra.mem_top swap (Subgroup.mem_top swap)
  change ((0 : ℤ), (1 : ℤ)) = (1, 0) at this
  exact zero_ne_one (congrArg Prod.fst this)

/-- `Λ_{H,0} = ℤ × ℤ`, `Λ_{H,n} = ℤ` (the diagonal) for `n ≥ 1`. -/
def T₂ (t : ℕ) : NormalizedTraces AutZZ ℤ (ℤ × ℤ) :=
  ⟨1, fun _ => t, fun _ n => if n = 0 then ⊤ else ⊥, fun _ _ x => x⟩

/-- Levels that shrink violate `LevelLaws`.
Catalogue: nt-con-decompletion-h-2. -/
theorem not_levelLaws_of_not_mono : ¬ (T₂ 0).LevelLaws (· = ⊥) := fun h => by
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Subalgebra ℤ (ℤ × ℤ)) :=
    h.mono ⊥ rfl 0 1 le_rfl zero_le_one Algebra.mem_top
  obtain ⟨k, hk⟩ := Algebra.mem_bot.mp h1
  have e1 : k = 1 := congrArg Prod.fst hk
  have e2 : k = 0 := congrArg Prod.snd hk
  omega

/-- The laws bind from the threshold on: with `n(H) = 1`, `Λ_{H,n} = ℤ` (`n ≥ 1`) satisfy
`LevelLaws` although `Λ_{H,0} = ℤ × ℤ` is not fixed by the swap.
Catalogue: nt-con-decompletion-h-2. -/
theorem levelLaws_T₂_one : (T₂ 1).LevelLaws (· = ⊤) := by
  have hbot : ∀ (H : Subgroup AutZZ) (n : ℕ), 1 ≤ n → (T₂ 1).level H n = ⊥ :=
    fun _ n hn => if_neg (by omega)
  refine ⟨fun H _ n hn x hx h _ => ?_, fun H _ n hn g x hx => ?_, fun H _ n m hn _ => ?_,
    fun _ _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨k, rfl⟩ := Algebra.mem_bot.mp ((hbot H n hn).le hx)
    exact h.commutes k
  · obtain ⟨k, rfl⟩ := Algebra.mem_bot.mp ((hbot H n hn).le hx)
    rw [hbot H n hn, show g • algebraMap ℤ (ℤ × ℤ) k = algebraMap ℤ (ℤ × ℤ) k from g.commutes k]
    exact Subalgebra.algebraMap_mem _ k
  · rw [hbot H n hn]
    exact bot_le

/-- Levels below the threshold do not enter `Λ_{H,∞}`: with `n(H) = 1`, `Λ_{H,∞} = ℤ`, not `ℤ × ℤ`.
Catalogue: nt-con-decompletion-h-2. -/
theorem decompletion_T₂ : (T₂ 1).decompletion ⊥ = ⊥ := by
  unfold NormalizedTraces.decompletion
  exact iSup_eq_bot.2 fun k =>
    show (if 1 + k = 0 then (⊤ : Subalgebra ℤ (ℤ × ℤ)) else ⊥) = ⊥ from if_neg (by omega)

end Swap

section Sign

/-- The group `{±1}`, as a bare type acting trivially on `ℤ`. -/
def Sgn : Type := ℤˣ

instance : CommGroup Sgn := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace Sgn := ⊥

instance : DiscreteTopology Sgn := ⟨rfl⟩

instance : MulSemiringAction Sgn ℤ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- `Λ_{H,n} = ℤ` for all `H`, `n`, with `n(H) = 0`. -/
def T₄ : NormalizedTraces Sgn ℤ ℤ := ⟨1, fun _ => 0, fun _ _ => ⊤, fun _ _ x => x⟩

/-- The constant tower satisfies `LevelLaws` for the trivial action.
Catalogue: nt-con-decompletion-h-2. -/
theorem levelLaws_T₄ : T₄.LevelLaws fun _ => True :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => Algebra.mem_top, fun _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ _ _ => le_rfl⟩

instance (H : Subgroup Sgn) [H.Normal] : MulSemiringAction (Sgn ⧸ H) (⊤ : Subalgebra ℤ ℤ) :=
  quotientAction H ⊤ (fun _ _ _ _ => rfl) fun _ _ _ => Algebra.mem_top

instance (H : Subgroup Sgn) [H.Normal] :
    MulDistribMulAction (Sgn ⧸ H) (GL (Fin 1) (⊤ : Subalgebra ℤ ℤ)) :=
  Matrix.GeneralLinearGroup.entrywiseMulDistribMulAction _ _ _

/-- `±1 ↦ (±1)` as `1 × 1` matrices. -/
def signGL : ℤˣ →* GL (Fin 1) (⊤ : Subalgebra ℤ ℤ) :=
  Units.map ((Matrix.scalar (Fin 1)).comp (algebraMap ℤ (⊤ : Subalgebra ℤ ℤ))).toMonoidHom

/-- The sign cocycle `Sgn/H → GL_1(ℤ)` for `H = 1`. -/
def signCocycle (H : Subgroup Sgn) [H.Normal] (hH : H ≤ ⊥) :
    groupCohomology.ContinuousCocycle₁ (Sgn ⧸ H) (GL (Fin 1) (⊤ : Subalgebra ℤ ℤ)) where
  toFun q := signGL (QuotientGroup.lift H (MonoidHom.id ℤˣ : Sgn →* ℤˣ) (hH.trans bot_le) q)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 continuous_of_discreteTopology
  map_mul' σ τ := by
    rw [map_mul, map_mul]
    congr 1
    induction σ using QuotientGroup.induction_on with | H g => rfl

/-- The class of the sign cocycle at level `0`. -/
def signClass (H : Subgroup Sgn) [H.Normal] (hH : H ≤ ⊥) :
    T₄.LevelH1 levelLaws_T₄ H trivial 0 le_rfl 1 :=
  Quotient.mk _ (signCocycle H hH)

/-- The inflation of the sign class to `H¹(Sgn, GL_1(ℤ))` is not the base point.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem levelInflation_sign_ne_one (H : Subgroup Sgn) [H.Normal] (hH : H ≤ ⊥) :
    T₄.levelInflation levelLaws_T₄ (H := H) trivial le_rfl 1 (signClass H hH) ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := Quotient.exact h
  have h1 := congrArg (fun u : GL (Fin 1) ℤ => (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0)
    (ha (show Sgn from (-1 : ℤˣ)))
  have h2 := congrArg (fun u : GL (Fin 1) ℤ => (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0)
    (inv_mul_cancel a)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one] at h1 h2
  change (1 : ℤ) = (↑a⁻¹ : Matrix (Fin 1) (Fin 1) ℤ) 0 0 * (-1) *
    (↑a : Matrix (Fin 1) (Fin 1) ℤ) 0 0 at h1
  change (↑a⁻¹ : Matrix (Fin 1) (Fin 1) ℤ) 0 0 * (↑a : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 at h2
  rw [mul_neg_one, neg_mul, h2] at h1
  exact absurd h1 (by decide)

/-- `i_H` of the sign class (`H = 1`) is not the base point.
Catalogue: nt-con-the-inflation-map-ih. -/
theorem inflationMap_sign_ne_one :
    T₄.inflationMap levelLaws_T₄ ⊥ trivial 1 (Quot.mk _ ⟨⟨0, le_rfl⟩, signClass ⊥ le_rfl⟩) ≠ 1 :=
  levelInflation_sign_ne_one ⊥ le_rfl

/-- In `H¹(Γ̃_1, GL_1(Λ_{1,∞}))` the sign class differs from the class of the trivial cocycle.
Catalogue: nt-not-notation-h-1-h-gl-d-h. -/
theorem h1Decompletion_sign_ne_one :
    (Quot.mk _ ⟨⟨0, le_rfl⟩, signClass ⊥ le_rfl⟩ : T₄.H1Decompletion levelLaws_T₄ ⊥ trivial 1) ≠
      Quot.mk _ ⟨⟨0, le_rfl⟩, (1 : T₄.LevelH1 levelLaws_T₄ ⊥ trivial 0 le_rfl 1)⟩ := by
  intro h
  apply inflationMap_sign_ne_one
  rw [h]
  refine Quotient.sound ⟨1, fun σ => ?_⟩
  simp only [inv_one, one_mul, mul_one, smul_one]
  exact (map_one (Matrix.GeneralLinearGroup.map (T₄.level ⊥ 0).val.toRingHom)).symm

/-- `i_G` of the sign class (at `H = 1`) is not the base point.
Catalogue: nt-con-the-inflation-map-ig. -/
theorem levelColimit_inflation_sign_ne_one :
    NormalizedTraces.LevelColimit.inflation T₄ levelLaws_T₄ (I := {H : Subgroup Sgn // H.Normal})
      Subtype.val (fun H => H.2) (fun _ => trivial) (fun _ _ h => h) 1
      (Quot.mk _ ⟨⟨(⟨⊥, inferInstance⟩, 0), le_rfl⟩, signClass ⊥ le_rfl⟩) ≠ 1 :=
  levelInflation_sign_ne_one ⊥ le_rfl

/-- The comparison map sends the sign class (at `G = 1`, `H₀ = Sgn`) off the base point.
Catalogue: nt-con-the-colimit-comparison-map-colim-g-h-1-h-gl-d-h-h-1-g0-gl-d. -/
theorem colimitComparison_sign_ne_one :
    T₄.colimitComparison levelLaws_T₄ ⊤ 1
      (Quot.mk _ ⟨⟨(⟨⊥, isOpen_discrete _, inferInstance, trivial⟩, 0), le_rfl⟩,
        signClass (⊥ ⊓ ⊤) inf_le_left⟩) ≠ 1 :=
  levelInflation_sign_ne_one _ inf_le_left

end Sign

section ThreeShift

namespace ThreeShift

/-- `ℤ_3` acting on `ℚ_3^{ℤ/3}` by cyclic shift through `ℤ_3 → ℤ/3`:
`(g • f)(i) = f(i - (g mod 3))`. -/
noncomputable abbrev shiftAction : MulSemiringAction (Multiplicative ℤ_[3]) (ZMod 3 → ℚ_[3]) where
  smul g f i := f (i - PadicInt.toZMod (Multiplicative.toAdd g))
  one_smul f := by
    funext i
    change f (i - PadicInt.toZMod 0) = f i
    rw [map_zero, sub_zero]
  mul_smul g h f := by
    funext i
    change f (i - PadicInt.toZMod (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
      f (i - PadicInt.toZMod (Multiplicative.toAdd g) - PadicInt.toZMod (Multiplicative.toAdd h))
    rw [map_add, sub_add_eq_sub_sub]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] shiftAction

/-- `(g • f)(i) = f(i - (g mod 3))`. -/
theorem shiftAction_apply (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) (i : ZMod 3) :
    (g • f) i = f (i - PadicInt.toZMod (Multiplicative.toAdd g)) :=
  rfl

/-- The constant functions `ℚ_3 ⊆ ℚ_3^{ℤ/3}`, as a `ℤ_3`-subalgebra. -/
def constSubalgebra : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ i, f i = f 0}
  mul_mem' {a b} ha hb i := by
    show a i * b i = a 0 * b 0
    rw [ha i, hb i]
  add_mem' {a b} ha hb i := by
    show a i + b i = a 0 + b 0
    rw [ha i, hb i]
  algebraMap_mem' _ _ := rfl

/-- `Λ̃^H = (ℚ_3^{ℤ/3})^H` as a `ℤ_3`-subalgebra. -/
def fixedSubalgebra (H : Subgroup (Multiplicative ℤ_[3])) : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ h ∈ H, h • f = f}
  mul_mem' {a b} ha hb h hh := by rw [smul_mul', ha h hh, hb h hh]
  add_mem' {a b} ha hb h hh := by rw [smul_add, ha h hh, hb h hh]
  algebraMap_mem' _ _ _ := rfl

/-- The constants are fixed by `ℤ_3`. -/
theorem smul_eq_of_mem_constSubalgebra {f : ZMod 3 → ℚ_[3]} (hf : f ∈ constSubalgebra)
    (g : Multiplicative ℤ_[3]) : g • f = f := by
  funext i
  rw [shiftAction_apply, hf, hf i]

/-- The normalized trace `R(f) = 3⁻¹ Σ_i f(i)` of `ℚ_3^{ℤ/3}/ℚ_3`. -/
noncomputable def avgThree (f : ZMod 3 → ℚ_[3]) : ZMod 3 → ℚ_[3] :=
  fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i

/-- Tate's normalized traces on `ℚ_3^{ℤ/3}`: `Λ_{H,0} = ℚ_3`, `Λ_{H,n} = Λ̃^H` (`n ≥ 1`). -/
noncomputable def tateTracesThree :
    NormalizedTraces (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) where
  c₂ := 1
  threshold _ := 0
  level H n := if n = 0 then constSubalgebra else fixedSubalgebra H
  trace _ n := if n = 0 then avgThree else id

/-- Tate's normalized-trace tower on the split `ℤ/3`-extension `ℚ_3^{ℤ/3}` of `ℚ_3` (`ℤ_3` acting
by cyclic shift through `ℤ_3 → ℤ/3`) satisfies the level laws of (TS2) for every subgroup: a
non-trivial action, and a tower that is not constant (`tateTracesThree_level_ne`).
Brinon–Conrad, CMI notes, §14.2, opening (before (14.2.1)), p. 243.
Catalogue: nt-con-decompletion-h-2. -/
theorem levelLaws_prepWitness : tateTracesThree.LevelLaws fun _ => True := by
  have hlev : ∀ H n, tateTracesThree.level H n =
      if n = 0 then constSubalgebra else fixedSubalgebra H := fun _ _ => rfl
  refine ⟨fun H _ n _ x hx h _ => ?_, fun H _ n _ g x hx => ?_, fun H _ n m _ hnm => ?_,
    fun H₁ H₂ _ _ hle n _ _ => ?_⟩
  · rw [hlev] at hx
    split_ifs at hx
    · exact smul_eq_of_mem_constSubalgebra hx h
    · exact hx h ‹_›
  · rw [hlev] at hx ⊢
    split_ifs at hx ⊢
    · rw [smul_eq_of_mem_constSubalgebra hx g]
      exact hx
    · intro h hh
      rw [← mul_smul, mul_comm, mul_smul, hx h hh]
  · rw [hlev, hlev]
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · rw [if_pos hn, if_pos hm]
      · rw [if_pos hn, if_neg hm]
        exact fun f hf h _ => smul_eq_of_mem_constSubalgebra hf h
    · rw [if_neg hn, if_neg (by omega)]
  · rw [hlev, hlev]
    split_ifs
    · exact le_rfl
    · exact fun f hf h hh => hf h (hle hh)

/-- The tower is not constant: `(1, 0, 0) ∈ Λ_{1,1} = Λ̃`, `∉ Λ_{1,0} = ℚ_3`.
Catalogue: nt-con-decompletion-h-2. -/
theorem tateTracesThree_level_ne :
    tateTracesThree.level ⊥ 1 ≠ tateTracesThree.level ⊥ 0 := by
  intro h
  have hx : (Pi.single 0 1 : ZMod 3 → ℚ_[3]) ∈ tateTracesThree.level ⊥ 1 := fun g hg => by
    rw [Subgroup.mem_bot.mp hg, one_smul]
  rw [h] at hx
  have := hx 1
  simp at this

end ThreeShift

end ThreeShift

end TateSen.InflationSanity
