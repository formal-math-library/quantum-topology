/-
Relations between the classes of link diagrams on a surface which hold for a local reason.
-/
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# Relations between classes of diagrams which hold for a local reason

Two closed link diagrams `D` and `D'` on a surface which differ only inside an open set `Ω` may
have classes which differ by a power of `-A³` for a reason which is visible in `Ω` alone: an
isotopy supported in `Ω`, or a Reidemeister move in a window of a chart inside `Ω`.  Then the
same relation holds between any two diagrams `E` and `E'`, with ends on the boundary, which look
like `D` and `D'` over `Ω` and agree with each other elsewhere.  This file gives the relation
`Skein.SurfaceDiagram.LocalEq` which says so, and its calculus.  It is the tool which carries
the invariance of the class of the shadow of a closed link, proved one local move at a time, to
the shadows of links with ends.

## Main definitions

* `Skein.SurfaceDiagram.AgreeOn Ω D D'`: the diagrams `D` and `D'` have the same curves and the
  same marks at the points of `Ω`.
* `Skein.SurfaceDiagram.LocalEq T R A B Ω m D D'`: the closed diagrams `D` and `D'` agree outside
  a closed subset of `Ω`, and any two diagrams of `(F, B)` which agree with them over `Ω` and
  with each other outside `Ω` have classes which differ by the factor `(-A³) ^ m`.

## Main results

* `Skein.SurfaceDiagram.exists_agreeOn_of_agreeOn_diff`: a closed diagram over `Ω` and a diagram
  outside a closed subset of `Ω` which agree in between are glued to one diagram.
* `Skein.SurfaceDiagram.LocalEq.trans`: local relations are composed.
* `Skein.SurfaceDiagram.LocalEq.mk_eq`: a local relation is a relation between the classes of
  the two closed diagrams.
* `Skein.SurfaceDiagram.LocalEq.of_isImage`: a diffeomorphism supported in a closed subset of
  `Ω` which carries every diagram to an isotopic one gives a local relation with factor `1`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B B' B'' : Set F}

/-! ### Diagrams which agree over a set -/

/-- The link diagrams `D` and `D'`, which may have different sets of marked boundary points,
**agree over** the subset `Ω` of the surface: at the points of `Ω` they have the same curves and
the same marks. -/
def AgreeOn (Ω : Set F) (D : SurfaceDiagram B) (D' : SurfaceDiagram B') : Prop :=
  ∀ q ∈ Ω, (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q

/-- A link diagram agrees with itself over every set. -/
theorem AgreeOn.refl (Ω : Set F) (D : SurfaceDiagram B) : D.AgreeOn Ω D :=
  fun _ _ => ⟨Iff.rfl, rfl⟩

/-- Agreement over a set is symmetric. -/
theorem AgreeOn.symm {Ω : Set F} {D : SurfaceDiagram B} {D' : SurfaceDiagram B'}
    (h : D.AgreeOn Ω D') : D'.AgreeOn Ω D :=
  fun q hq => ⟨(h q hq).1.symm, (h q hq).2.symm⟩

/-- Agreement over a set is transitive. -/
theorem AgreeOn.trans {Ω : Set F} {D : SurfaceDiagram B} {D' : SurfaceDiagram B'}
    {D'' : SurfaceDiagram B''} (h : D.AgreeOn Ω D') (h' : D'.AgreeOn Ω D'') : D.AgreeOn Ω D'' :=
  fun q hq => ⟨(h q hq).1.trans (h' q hq).1, (h q hq).2.trans (h' q hq).2⟩

/-- Diagrams which agree over a set agree over every smaller set. -/
theorem AgreeOn.mono {Ω Ω' : Set F} {D : SurfaceDiagram B} {D' : SurfaceDiagram B'}
    (h : D.AgreeOn Ω D') (hΩ : Ω' ⊆ Ω) : D.AgreeOn Ω' D' :=
  fun q hq => h q (hΩ hq)

/-- Diagrams which agree over two sets agree over their union. -/
theorem AgreeOn.union {Ω Ω' : Set F} {D : SurfaceDiagram B} {D' : SurfaceDiagram B'}
    (h : D.AgreeOn Ω D') (h' : D.AgreeOn Ω' D') : D.AgreeOn (Ω ∪ Ω') D' :=
  fun q hq => hq.elim (h q) (h' q)

/-- Two diagrams of the same marked surface which agree everywhere are equal. -/
theorem AgreeOn.eq_of_univ {D D' : SurfaceDiagram B} (h : D.AgreeOn univ D') : D = D' :=
  ext' (Set.ext fun q => (h q (mem_univ q)).1) (funext fun q => (h q (mem_univ q)).2)

/-- **Gluing two diagrams.**  Let `Ω` be an open subset of the surface and `K` a closed subset
of `Ω`.  A closed diagram `D` and a diagram `E` of `(F, B)` which agree over `Ω \ K` are glued:
there is a diagram of `(F, B)` which agrees with `D` over `Ω` and with `E` outside `K`. -/
theorem exists_agreeOn_of_agreeOn_diff [T2Space F] {Ω K : Set F} (hΩ : IsOpen Ω)
    (hK : IsClosed K) (hKΩ : K ⊆ Ω) {D : SurfaceDiagram (∅ : Set F)} {E : SurfaceDiagram B}
    (h : D.AgreeOn (Ω \ K) E) :
    ∃ E' : SurfaceDiagram B, D.AgreeOn Ω E' ∧ E'.AgreeOn Kᶜ E := by
  classical
  -- the curves: those of `D` over `Ω`, those of `E` outside `K`
  set C : Set F := (Ωᶜ ∪ D.carrier) ∩ (K ∪ E.carrier) with hC
  have hCΩ : ∀ q ∈ Ω, (q ∈ C ↔ q ∈ D.carrier) := by
    intro q hq
    constructor
    · rintro ⟨h1 | h1, -⟩
      · exact absurd hq h1
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      by_cases hqK : q ∈ K
      · exact Or.inl hqK
      · exact Or.inr ((h q ⟨hq, hqK⟩).1.1 h1)
  have hCK : ∀ q ∉ K, (q ∈ C ↔ q ∈ E.carrier) := by
    intro q hq
    constructor
    · rintro ⟨-, h1 | h1⟩
      · exact absurd h1 hq
      · exact h1
    · intro h1
      refine ⟨?_, Or.inr h1⟩
      by_cases hqΩ : q ∈ Ω
      · exact Or.inr ((h q ⟨hqΩ, hq⟩).1.2 h1)
      · exact Or.inl hqΩ
  have hCΩ' : C ∩ Ω = D.carrier ∩ Ω :=
    Set.ext fun q => ⟨fun hq => ⟨(hCΩ q hq.2).1 hq.1, hq.2⟩,
      fun hq => ⟨(hCΩ q hq.2).2 hq.1, hq.2⟩⟩
  have hCK' : C ∩ Kᶜ = E.carrier ∩ Kᶜ :=
    Set.ext fun q => ⟨fun hq => ⟨(hCK q hq.2).1 hq.1, hq.2⟩,
      fun hq => ⟨(hCK q hq.2).2 hq.1, hq.2⟩⟩
  -- the marks
  set m : (q : F) → Filter.Germ (𝓝 q) Prop := fun q => if q ∈ Ω then D.mark q else E.mark q
    with hm
  have hmΩ : ∀ q ∈ Ω, m q = D.mark q := fun q hq => by simp only [hm, if_pos hq]
  have hmK : ∀ q ∉ K, m q = E.mark q := by
    intro q hq
    by_cases hqΩ : q ∈ Ω
    · rw [hmΩ q hqΩ]
      exact (h q ⟨hqΩ, hq⟩).2
    · simp only [hm, if_neg hqΩ]
  have hKo : IsOpen Kᶜ := hK.isOpen_compl
  have hcover : ∀ q, q ∈ Ω ∨ q ∉ K := fun q => by
    by_cases hq : q ∈ K
    · exact Or.inl (hKΩ hq)
    · exact Or.inr hq
  have hclosed : IsClosed C :=
    (hΩ.isClosed_compl.union D.isCompact_carrier.isClosed).inter
      (hK.union E.isCompact_carrier.isClosed)
  have hsub : C ⊆ D.carrier ∪ E.carrier := by
    rintro q ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (hKΩ h2) h1
      · exact Or.inr h2
    · exact Or.inl h1
  refine ⟨⟨C, m, (D.isCompact_carrier.union E.isCompact_carrier).of_isClosed_subset hclosed hsub,
    ?_, ?_, ?_⟩, fun q hq => ⟨(hCΩ q hq).symm, (hmΩ q hq).symm⟩,
    fun q hq => ⟨hCK q hq, hmK q hq⟩⟩
  · intro q hq
    rcases hcover q with hqΩ | hqK
    · rw [hmΩ q hqΩ]
      rcases D.local_model q ((hCΩ q hqΩ).1 hq) with h1 | h1 | h1
      · exact Or.inl ((isArcAt_congr hΩ hqΩ hCΩ').2 h1)
      · exact Or.inr (Or.inl ((isCrossingAt_congr hΩ hqΩ hCΩ' _).2 h1))
      · exact Or.inr (Or.inr ((isEndAt_congr hΩ hqΩ hCΩ').2 h1))
    · rw [hmK q hqK]
      rcases E.local_model q ((hCK q hqK).1 hq) with h1 | h1 | h1
      · exact Or.inl ((isArcAt_congr hKo hqK hCK').2 h1)
      · exact Or.inr (Or.inl ((isCrossingAt_congr hKo hqK hCK' _).2 h1))
      · exact Or.inr (Or.inr ((isEndAt_congr hKo hqK hCK').2 h1))
  · intro q hq
    rcases hcover q with hqΩ | hqK
    · rw [hmΩ q hqΩ] at hq ⊢
      exact D.mark_eq q fun h1 => hq ((isCrossingAt_congr hΩ hqΩ hCΩ' _).2 h1)
    · rw [hmK q hqK] at hq ⊢
      exact E.mark_eq q fun h1 => hq ((isCrossingAt_congr hKo hqK hCK' _).2 h1)
  · intro q hq hb
    rcases hcover q with hqΩ | hqK
    · obtain ⟨-, b, hb', -⟩ := D.end_mem q ((hCΩ q hqΩ).1 hq) hb
      exact absurd hb' (Set.notMem_empty b)
    · exact E.end_mem q ((hCK q hqK).1 hq) hb

/-! ### Local relations -/

/-- The closed link diagrams `D` and `D'` are **locally equal in `Ω` up to the factor
`(-A³) ^ m`**, for diagrams of the marked surface `(F, B)`: they agree outside a closed subset
of `Ω`, and whenever two diagrams `E` and `E'` of `(F, B)` agree with `D` and with `D'` over
`Ω` and with each other outside `Ω`, the class of `E` is `(-A³) ^ m` times the class of `E'` in
the module `LoopSkein T R A B`. -/
def LocalEq (T : Set F → Prop) (R : Type*) [CommRing R] (A : Rˣ) (B : Set F) (Ω : Set F) (m : ℤ)
    (D D' : SurfaceDiagram (∅ : Set F)) : Prop :=
  (∃ K : Set F, IsClosed K ∧ K ⊆ Ω ∧ D.AgreeOn Kᶜ D') ∧
  ∀ E E' : SurfaceDiagram B, D.AgreeOn Ω E → D'.AgreeOn Ω E' → E.AgreeOn Ωᶜ E' →
    LoopSkein.mk T R A E = (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk T R A E'

variable {T : Set F → Prop} {R : Type*} [CommRing R] {A : Rˣ}

/-- The factor of a local relation may be replaced by an equal one. -/
theorem LocalEq.congr {Ω : Set F} {m m' : ℤ} {D D' : SurfaceDiagram (∅ : Set F)}
    (h : LocalEq T R A B Ω m D D') (hm : m = m') : LocalEq T R A B Ω m' D D' :=
  hm ▸ h

/-- A closed diagram is locally equal to itself, with factor `1`. -/
theorem LocalEq.refl (Ω : Set F) (D : SurfaceDiagram (∅ : Set F)) :
    LocalEq T R A B Ω 0 D D := by
  refine ⟨⟨∅, isClosed_empty, empty_subset _, AgreeOn.refl _ D⟩, fun E E' hE hE' hoff => ?_⟩
  have h1 : E = E' := by
    refine AgreeOn.eq_of_univ fun q _ => ?_
    by_cases hq : q ∈ Ω
    · exact (hE.symm.trans hE') q hq
    · exact hoff q hq
  rw [h1, zpow_zero, Units.val_one, one_smul]

/-- A local relation read backwards has the inverse factor. -/
theorem LocalEq.symm {Ω : Set F} {m : ℤ} {D D' : SurfaceDiagram (∅ : Set F)}
    (h : LocalEq T R A B Ω m D D') : LocalEq T R A B Ω (-m) D' D := by
  obtain ⟨⟨K, hK, hKΩ, hDD'⟩, h2⟩ := h
  refine ⟨⟨K, hK, hKΩ, hDD'.symm⟩, fun E E' hE hE' hoff => ?_⟩
  rw [h2 E' E hE' hE hoff.symm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul]

/-- **Local relations are composed**: the factors are multiplied. -/
theorem LocalEq.trans [T2Space F] {Ω : Set F} (hΩ : IsOpen Ω) {m m' : ℤ}
    {D D' D'' : SurfaceDiagram (∅ : Set F)} (h : LocalEq T R A B Ω m D D')
    (h' : LocalEq T R A B Ω m' D' D'') : LocalEq T R A B Ω (m + m') D D'' := by
  obtain ⟨⟨K, hK, hKΩ, hDD'⟩, h2⟩ := h
  obtain ⟨⟨K', hK', hK'Ω, hD'D''⟩, h2'⟩ := h'
  refine ⟨⟨K ∪ K', hK.union hK', union_subset hKΩ hK'Ω, ?_⟩, fun E E'' hE hE'' hoff => ?_⟩
  · exact (hDD'.mono (compl_subset_compl.2 subset_union_left)).trans
      (hD'D''.mono (compl_subset_compl.2 subset_union_right))
  · -- the diagram in between: `D'` over `Ω`, and `E` outside `K`
    have hglue : D'.AgreeOn (Ω \ K) E :=
      ((hDD'.symm.mono (fun q hq => hq.2)).trans (hE.mono sdiff_subset))
    obtain ⟨E', hE'Ω, hE'K⟩ := exists_agreeOn_of_agreeOn_diff hΩ hK hKΩ hglue
    have hoff' : E'.AgreeOn Ωᶜ E := hE'K.mono (compl_subset_compl.2 hKΩ)
    rw [h2 E E' hE hE'Ω hoff'.symm, h2' E' E'' hE'Ω hE'' (hoff'.trans hoff), smul_smul,
      ← Units.val_mul, ← zpow_add]

/-- A local relation holds in every larger set. -/
theorem LocalEq.mono {Ω Ω' : Set F} {m : ℤ} {D D' : SurfaceDiagram (∅ : Set F)}
    (h : LocalEq T R A B Ω m D D') (hΩ : Ω ⊆ Ω') : LocalEq T R A B Ω' m D D' := by
  obtain ⟨⟨K, hK, hKΩ, hDD'⟩, h2⟩ := h
  refine ⟨⟨K, hK, hKΩ.trans hΩ, hDD'⟩, fun E E' hE hE' hoff =>
    h2 E E' (hE.mono hΩ) (hE'.mono hΩ) fun q hq => ?_⟩
  by_cases hq' : q ∈ Ω'
  · have hqK : q ∈ Kᶜ := fun hqK => hq (hKΩ hqK)
    exact ⟨((hE q hq').1.symm.trans (hDD' q hqK).1).trans (hE' q hq').1,
      ((hE q hq').2.symm.trans (hDD' q hqK).2).trans (hE' q hq').2⟩
  · exact hoff q hq'

/-- **A local relation is a relation between the classes of the closed diagrams.** -/
theorem LocalEq.mk_eq {Ω : Set F} {m : ℤ} {D D' : SurfaceDiagram (∅ : Set F)}
    (h : LocalEq T R A (∅ : Set F) Ω m D D') :
    LoopSkein.mk T R A D = (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk T R A D' := by
  obtain ⟨⟨K, -, hKΩ, hDD'⟩, h2⟩ := h
  exact h2 D D' (AgreeOn.refl _ D) (AgreeOn.refl _ D') (hDD'.mono (compl_subset_compl.2 hKΩ))

/-! ### Local relations from diffeomorphisms with small support -/

/-- A diagram agrees with its image under a diffeomorphism outside every closed set outside of
which the diffeomorphism is the identity. -/
theorem IsImage.agreeOn_compl {K : Set F} (hK : IsClosed K) {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hφK : ∀ q ∉ K, φ q = q) {D D' : SurfaceDiagram B} (h : IsImage φ D D') :
    D.AgreeOn Kᶜ D' := by
  intro q hq
  have hφq : φ q = q := hφK q hq
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    constructor
    · intro h1
      exact ⟨q, h1, hφq⟩
    · rintro ⟨x, hx, hxq⟩
      have h1 : x = q := φ.injective (hxq.trans hφq.symm)
      rwa [← h1]
  · obtain ⟨N, hN⟩ := exists_germ_eq (D'.mark q)
    have h1 : D.mark q = ((fun x => φ x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
      h.2 q N ((mark_congr D' hφq.symm _).1 hN)
    rw [h1, hN, germ_eq_iff]
    filter_upwards [hK.isOpen_compl.mem_nhds hq] with x hx
    rw [hφK x hx]

/-- The images under a diffeomorphism of two diagrams which agree over a set agree over this
set, if the diffeomorphism maps the complement of the set into itself. -/
theorem IsImage.agreeOn_of_agreeOn {Ω : Set F} {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hφΩ : ∀ q ∈ Ω, φ.symm q ∈ Ω) {D D₁ : SurfaceDiagram B} {E E₁ : SurfaceDiagram B'}
    (hD : IsImage φ D D₁) (hE : IsImage φ E E₁) (h : D.AgreeOn Ω E) : D₁.AgreeOn Ω E₁ := by
  intro q hq
  have hp := hφΩ q hq
  have hφp : φ (φ.symm q) = q := φ.apply_symm_apply q
  have hmem : ∀ {B₀ : Set F} {X X₁ : SurfaceDiagram B₀}, IsImage φ X X₁ →
      (q ∈ X₁.carrier ↔ φ.symm q ∈ X.carrier) := by
    intro B₀ X X₁ hX
    rw [← hX.1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [φ.symm_apply_apply]
    · intro hx
      exact ⟨φ.symm q, hx, hφp⟩
  refine ⟨(hmem hD).trans ((h _ hp).1.trans (hmem hE).symm), ?_⟩
  obtain ⟨N, hN⟩ := exists_germ_eq (E₁.mark q)
  have h1 : E.mark (φ.symm q) =
      ((fun x => φ x ∈ N : F → Prop) : Filter.Germ (𝓝 (φ.symm q)) Prop) :=
    hE.2 (φ.symm q) N ((mark_congr E₁ hφp.symm _).1 hN)
  rw [← (h _ hp).2] at h1
  have h2 := (hD.mark_iff φ.toHomeomorph (φ.symm q) N).2 h1
  rw [hN]
  exact (mark_congr D₁ hφp _).1 h2

/-- **Isotopies with small support give local relations.**  Let `φ` be a diffeomorphism of the
surface which is the identity outside a closed subset `K` of `Ω`, fixes the marked points and
carries every diagram of `(F, B)` to an isotopic one.  Then every closed diagram is locally
equal in `Ω` to its image under `φ`, with factor `1`. -/
theorem LocalEq.of_isImage {Ω K : Set F} (hK : IsClosed K) (hKΩ : K ⊆ Ω)
    {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F} (hφK : ∀ q ∉ K, φ q = q) (hφB : ∀ b ∈ B, φ b = b)
    (hφ : ∀ E E' : SurfaceDiagram B, IsImage φ E E' → E.IsotopicB E')
    {D D' : SurfaceDiagram (∅ : Set F)} (h : IsImage φ D D') : LocalEq T R A B Ω 0 D D' := by
  refine ⟨⟨K, hK, hKΩ, h.agreeOn_compl hK hφK⟩, fun E E' hE hE' hoff => ?_⟩
  have hφΩ : ∀ q ∈ Ω, φ.symm q ∈ Ω := by
    intro q hq
    by_contra hcon
    have h1 : φ (φ.symm q) = φ.symm q := hφK _ fun h2 => hcon (hKΩ h2)
    rw [φ.apply_symm_apply] at h1
    exact hcon (h1 ▸ hq)
  obtain ⟨E₂, hE₂⟩ := exists_isImage φ hφB E
  have h1 : E₂ = E' := by
    refine AgreeOn.eq_of_univ fun q _ => ?_
    by_cases hq : q ∈ Ω
    · exact ((IsImage.agreeOn_of_agreeOn hφΩ h hE₂ hE).symm.trans hE') q hq
    · exact ((hE₂.agreeOn_compl hK hφK).symm.mono (compl_subset_compl.2 hKΩ) |>.trans hoff) q hq
  rw [LoopSkein.mk_eq_of_isotopic T R A (hφ E E₂ hE₂), h1, zpow_zero, Units.val_one, one_smul]

/-! ### Local relations from moves in a window of a chart -/

/-- **Relations in a window of a chart are local.**  Let `e` be a plane chart whose domain lies
in `Ω`, and `W` a set of the plane contained in a compact subset of the image of the chart.  Let
the closed diagrams `D` and `D'` agree outside the part of the chart over `W`.  If the classes
of any two diagrams of `(F, B)` which agree with `D` and `D'` over the domain of the chart and
with each other outside the part of the chart over `W` differ by the factor `(-A³) ^ m`, then
`D` and `D'` are locally equal in `Ω` up to this factor. -/
theorem LocalEq.of_window [T2Space F] {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {W W' : Set (EuclideanSpace ℝ (Fin 2))} (hW' : IsCompact W') (hWW' : W ⊆ W')
    (hW't : W' ⊆ e.target) {Ω : Set F} (hΩ : e.source ⊆ Ω) {m : ℤ}
    {D D' : SurfaceDiagram (∅ : Set F)}
    (hoff : ∀ q, (q ∈ e.source → e q ∉ W) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q)
    (h : ∀ E E' : SurfaceDiagram B, D.AgreeOn e.source E → D'.AgreeOn e.source E' →
      (∀ q, (q ∈ e.source → e q ∉ W) →
        (q ∈ E.carrier ↔ q ∈ E'.carrier) ∧ E.mark q = E'.mark q) →
      LoopSkein.mk T R A E = (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk T R A E') :
    LocalEq T R A B Ω m D D' := by
  have hKc : IsClosed (e.symm '' W') :=
    (hW'.image_of_continuousOn (e.continuousOn_symm.mono hW't)).isClosed
  have hKs : e.symm '' W' ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hW't hz)
  have hnot : ∀ q, q ∉ e.symm '' W' → q ∈ e.source → e q ∉ W := fun q hq hqs hqW =>
    hq ⟨e q, hWW' hqW, e.left_inv hqs⟩
  refine ⟨⟨e.symm '' W', hKc, hKs.trans hΩ, fun q hq => hoff q (hnot q hq)⟩,
    fun E E' hE hE' hoffE => h E E' (hE.mono hΩ) (hE'.mono hΩ) fun q hq => ?_⟩
  by_cases hqΩ : q ∈ Ω
  · exact ⟨((hE q hqΩ).1.symm.trans (hoff q hq).1).trans (hE' q hqΩ).1,
      ((hE q hqΩ).2.symm.trans (hoff q hq).2).trans (hE' q hqΩ).2⟩
  · exact hoffE q hqΩ

end SurfaceDiagram

end Skein
