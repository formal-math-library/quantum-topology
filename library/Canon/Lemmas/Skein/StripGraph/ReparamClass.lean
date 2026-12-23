/-
The states of a banded graph with reparametrised strips.
-/
import Canon.Lemmas.Skein.StripGraph.StateClass
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.LoopSign

/-!
# Reparametrised banded graphs

Let `G'` be obtained from a banded graph `G` by reversing some edges, by reparametrising each
strip across by an injective continuous map of `[-1, 1]` into itself, increasing or decreasing,
and by shrinking the discs.  Then a state of `G'` is homotopic in the surface to a state of `G`,
the ends of the strands sliding along the ends of the strips, with the diagram of every edge
turned over or reflected accordingly.  The coefficients of the Jones–Wenzl idempotents are
invariant under both reflections, so the coloured graphs have one skein element.

## Main results

* `TemperleyLiebB.exists_equiv_diagram_reparam`: the two reflections on diagrams.
* `Skein.StripGraph.exists_homotopy_of_reparam`: the homotopy between the states.
* `Skein.HomotopyInvariant.isColouredSkein_iff_of_reparam`: the two graphs have the same element,
  if homotopic systems of curves have the same class.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace TemperleyLiebB

variable {k : Type*} [CommRing k] {δ : k} {n : ℕ}

/-- The Jones–Wenzl element takes one value on a diagram and on its reflection in a horizontal
line. -/
theorem jonesWenzl_repr_flip (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))
    (D : Diagram n n) :
    (TL.basis k δ n).repr (jonesWenzl k δ n) D.flip =
      (TL.basis k δ n).repr (jonesWenzl k δ n) D := by
  have hinj : Function.Injective (Diagram.flip : Diagram n n → Diagram n n) :=
    Function.LeftInverse.injective Diagram.flip_flip
  have key : ∀ x : Diagram n n →₀ k, (flipLin x) D.flip = x D := fun x =>
    Finsupp.mapDomain_apply hinj x D
  conv_lhs => rw [← flip_jonesWenzl hΔ]
  exact key _

/-- The Jones–Wenzl element takes one value on a diagram and on its left-right reflection. -/
theorem jonesWenzl_repr_mirrorCast
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) (D : Diagram n n) :
    (TL.basis k δ n).repr (jonesWenzl k δ n) (D.mirrorCast rfl rfl) =
      (TL.basis k δ n).repr (jonesWenzl k δ n) D := by
  let M : TL k δ n →ₗ[k] TL k δ n := mirrorLin rfl rfl
  have hinj : Function.Injective (Diagram.mirrorCast (rfl : n = n) (rfl : n = n)) :=
    Function.LeftInverse.injective (Diagram.mirrorCast_mirrorCast rfl rfl)
  have key : ∀ (x : TL k δ n) (E : Diagram n n),
      (TL.basis k δ n).repr (M x) (E.mirrorCast rfl rfl) = (TL.basis k δ n).repr x E := fun x E =>
    Finsupp.mapDomain_apply hinj (x : Diagram n n →₀ k) E
  have hmul : ∀ x y, M (x * y) = M x * M y := fun x y => mirrorLin_compose δ rfl rfl rfl y x
  have hbasis : ∀ E, M (TL.basis k δ n E) = TL.basis k δ n (E.mirrorCast rfl rfl) := fun E => by
    rw [TL.basis_apply, TL.basis_apply]
    exact mirrorLin_single rfl rfl E 1
  have heps : TL.eps k δ n (M (jonesWenzl k δ n)) = 1 := by
    have h := key (jonesWenzl k δ n) (Diagram.id n)
    rw [Diagram.mirrorCast_id] at h
    exact h.trans (eps_jonesWenzl δ n)
  have hkill : ∀ E, E ≠ Diagram.id n → M (jonesWenzl k δ n) * TL.basis k δ n E = 0 := by
    intro E hE
    have hE' : E.mirrorCast rfl rfl ≠ Diagram.id n := fun h => hE (by
      rw [← Diagram.mirrorCast_mirrorCast rfl rfl E, h, Diagram.mirrorCast_id])
    have h := congrArg M (jonesWenzl_mul_basis hΔ hE')
    rwa [map_zero, hmul, hbasis, Diagram.mirrorCast_mirrorCast rfl rfl E] at h
  have heq : M (jonesWenzl k δ n) = jonesWenzl k δ n :=
    TL.clasp_unique (eps_jonesWenzl δ n) (fun _ h => jonesWenzl_mul_basis hΔ h) heps hkill
  conv_lhs => rw [← heq]
  exact key _ _

/-- Turning an edge round and reflecting it across act bijectively on diagrams, as they act on
the ends of the strands, and keep the coefficients of the Jones–Wenzl element. -/
theorem exists_equiv_diagram_reparam
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) (r : Bool)
    {σ : Fin n → Fin n} (hσ : σ = id ∨ σ = Fin.rev) :
    ∃ T : Diagram n n ≃ Diagram n n,
      (∀ D i, (T D).1 ((bif r then Sum.swap else id) (Sum.map σ σ i)) =
        (bif r then Sum.swap else id) (Sum.map σ σ (D.1 i))) ∧
      ∀ D, (TL.basis k δ n).repr (jonesWenzl k δ n) (T D) =
        (TL.basis k δ n).repr (jonesWenzl k δ n) D := by
  obtain ⟨T₁, h1, hc1⟩ : ∃ T : Diagram n n ≃ Diagram n n,
      (∀ D i, (T D).1 (Sum.map σ σ i) = Sum.map σ σ (D.1 i)) ∧
      ∀ D, (TL.basis k δ n).repr (jonesWenzl k δ n) (T D) =
        (TL.basis k δ n).repr (jonesWenzl k δ n) D := by
    rcases hσ with rfl | rfl
    · exact ⟨Equiv.refl _, fun D i => by simp, fun D => rfl⟩
    · refine ⟨⟨fun D => D.mirrorCast rfl rfl, fun D => D.mirrorCast rfl rfl,
        Diagram.mirrorCast_mirrorCast rfl rfl, Diagram.mirrorCast_mirrorCast rfl rfl⟩,
        fun D i => ?_, jonesWenzl_repr_mirrorCast hΔ⟩
      have hmap : ∀ x : Fin n ⊕ Fin n,
          mirrorEquiv (rfl : n = n) (rfl : n = n) x = Sum.map Fin.rev Fin.rev x := by
        rintro (x | x) <;> rfl
      show mirrorCast rfl rfl D.1 _ = _
      rw [← hmap, mirrorCast_apply, hmap]
  cases r
  · exact ⟨T₁, h1, hc1⟩
  · refine ⟨T₁.trans ⟨Diagram.flip, Diagram.flip, Diagram.flip_flip, Diagram.flip_flip⟩,
      fun D i => ?_, fun D => (jonesWenzl_repr_flip hΔ (T₁ D)).trans (hc1 D)⟩
    show Sum.swap ((T₁ D).1 (Sum.swap (Sum.swap (Sum.map σ σ i)))) = Sum.swap _
    rw [Sum.swap_swap, h1]

end TemperleyLiebB

namespace Skein

/-- The difference of two continuous functions on an interval which take no common value has one
sign. -/
theorem mul_pos_sub_of_forall_ne {A B : ℝ → ℝ} (hA : ContinuousOn A (Icc (-1) 1))
    (hB : ContinuousOn B (Icc (-1) 1))
    (hne : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, A s ≠ B t) {s t s' t' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) : 0 < (A s - B t) * (A s' - B t') := by
  set g : ℝ × ℝ → ℝ := fun p => A p.1 - B p.2
  have hg : ContinuousOn g (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    (hA.comp continuousOn_fst fun p hp => hp.1).sub (hB.comp continuousOn_snd fun p hp => hp.2)
  have hS := (isPreconnected_Icc.prod isPreconnected_Icc).image g hg
  by_contra hle
  have h0 : (0 : ℝ) ∈ g '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    have h1 := mem_image_of_mem g (show (s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨hs, ht⟩)
    have h2 := mem_image_of_mem g (show (s', t') ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨hs', ht'⟩)
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hS.Icc_subset h2 h1 ⟨h4, h3⟩
    · exact hS.Icc_subset h1 h2 ⟨h3, h4⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := h0
  exact hne x hx y hy (sub_eq_zero.1 hxy)

namespace StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- At a vertex the arguments of two ends of strands differ in the same sense as those of two
points placed on the ends of the strips in the same order. -/
theorem mul_pos_sub_key (G : StripGraph F nV nE) {colour : Fin nE → ℕ} {v : Fin nV}
    {θ : Fin nE × Bool → ℝ → ℝ}
    (hθ : ∀ h ∈ G.halfEdges v, ContinuousOn (θ h) (Icc (-1) 1))
    (hθi : ∀ h ∈ G.halfEdges v, ∀ h' ∈ G.halfEdges v, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, θ h s = θ h' s' → h = h' ∧ s = s')
    {q : ∀ e, Fin (colour e) → ℝ} (hq : ∀ e, StrictMono (q e))
    (hqI : ∀ e k, q e k ∈ Icc (-1 : ℝ) 1) {i j : Σ h : G.halfEdges v, Fin (colour h.1.1)}
    (hij : i ≠ j) :
    0 < (θ i.1.1 (cableCentre (colour i.1.1.1) i.2) - θ j.1.1 (cableCentre (colour j.1.1.1) j.2)) *
      (θ i.1.1 (q i.1.1.1 i.2) - θ j.1.1 (q j.1.1.1 j.2)) := by
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  by_cases hh : i.1 = j.1
  · obtain ⟨h, k⟩ := i
    obtain ⟨h', l⟩ := j
    obtain rfl : h = h' := hh
    have hkl : k ≠ l := fun hkl => hij (by rw [hkl])
    have hinj : InjOn (θ h.1) (Icc (-1) 1) := fun s hs t ht he =>
      (hθi h.1 h.2 h.1 h.2 s hs t ht he).2
    have hlt : ∀ k l : Fin (colour h.1.1), k < l →
        0 < (θ h.1 (cableCentre _ k) - θ h.1 (cableCentre _ l)) *
          (θ h.1 (q _ k) - θ h.1 (q _ l)) := by
      intro k l hlt
      rcases (hθ h.1 h.2).strictMonoOn_of_injOn_Icc' (by norm_num) hinj with hm | hm
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hm (hc k) (hc l) (strictMono_cableCentre _ hlt)))
          (sub_neg.2 (hm (hqI _ k) (hqI _ l) (hq _ hlt)))
      · exact mul_pos (sub_pos.2 (hm (hc k) (hc l) (strictMono_cableCentre _ hlt)))
          (sub_pos.2 (hm (hqI _ k) (hqI _ l) (hq _ hlt)))
    rcases hkl.lt_or_gt with hlt' | hlt'
    · exact hlt k l hlt'
    · have := hlt l k hlt'
      linarith
  · exact mul_pos_sub_of_forall_ne (hθ _ i.1.2) (hθ _ j.1.2)
      (fun s hs t ht he => hh (Subtype.ext (hθi _ i.1.2 _ j.1.2 s hs t ht he).1))
      (hc i.2) (hc j.2) (hqI _ i.2) (hqI _ j.2)

variable (G G' : StripGraph F nV nE) {colour : Fin nE → ℕ} {rev : Fin nE → Bool}

/-- **States of a reparametrised graph.**  If the ends of the strands of `G'` lie on the ends of
the strips of `G` in the order of those of `G`, up to reversing edges and renumbering strands, and
the cells of `G'` lie in those of `G`, then a framed state of `G'` is homotopic to a framed state
of `G` with the corresponding diagrams. -/
theorem exists_homotopy_of_reparam (hends : ∀ e b, G'.ends e b = G.ends e (xor b (rev e)))
    (hdisc : ∀ v, G'.disc v ⊆ G.disc v)
    (hstrip : ∀ e, G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
    {σ : ∀ e, Equiv.Perm (Fin (colour e))} {q : ∀ e, Fin (colour e) → ℝ}
    (hq : ∀ e, StrictMono (q e)) (hqI : ∀ e k, q e k ∈ Icc (-1 : ℝ) 1)
    (hpt : ∀ e b k, G'.endPoint colour e (xor b (rev e)) (σ e k) =
      G.strip e (if b then 1 else 0, q e k))
    {D D' : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
    (hD : ∀ e i, (D' e).1 ((bif rev e then Sum.swap else id) (Sum.map (σ e) (σ e) i)) =
      (bif rev e then Sum.swap else id) (Sum.map (σ e) (σ e) ((D e).1 i)))
    {C C' : Set F} (hC : G.IsState colour D C) (hC' : G'.IsState colour D' C')
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1) :
    ∃ Φ : ℝ × F → F, ContinuousOn Φ (Icc 0 1 ×ˢ C') ∧ (∀ x ∈ C', Φ (0, x) = x) ∧
      InjOn (fun x => Φ (1, x)) C' ∧ (fun x => Φ (1, x)) '' C' = C := by
  classical
  let K : Fin nV ⊕ Fin nE → Set F := fun c =>
    c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)
  let K₀ : Fin nV ⊕ Fin nE → Set F := fun c =>
    c.elim G'.disc fun e => G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)
  have hparam : ∀ c, ∃ φ : ℂ → F, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = K c := by
    rintro (v | e)
    · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_disc_param v
      exact ⟨φ, h1, h2, h3⟩
    · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_strip_param e
      exact ⟨φ, h1, h2, h3⟩
  choose φ hφ hinj himg using hparam
  have hK₀ : ∀ c, IsClosed (K₀ c) := by
    rintro (v | e)
    · obtain ⟨ψ, h1, -, h3, -⟩ := G'.exists_disc_param v
      show IsClosed (G'.disc v)
      rw [← h3]
      exact ((isCompact_closedBall _ _).image_of_continuousOn h1).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G'.contMDiffOn_strip e).continuousOn).isClosed
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := exists_loops_of_framedLink hL
  obtain ⟨n', γ', hγ', hγp', hγi', hγC'⟩ := exists_loops_of_framedLink hL'
  -- the points of the cables of both graphs, and the paths between them
  let p₀ : (Σ h : Fin nE × Bool, Fin (colour h.1)) → F := fun i =>
    G.strip i.1.1 (if i.1.2 then 1 else 0, q i.1.1 i.2)
  have hp₀ : ∀ i, p₀ i = G'.endPoint colour i.1.1 (xor i.1.2 (rev i.1.1)) (σ i.1.1 i.2) := fun i =>
    (hpt i.1.1 i.1.2 i.2).symm
  have hpar : ∀ (b : Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ((if b then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun b s hs =>
    ⟨by cases b <;> simp, hs⟩
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hp₀i : Function.Injective p₀ := by
    rintro ⟨⟨e, b⟩, k⟩ ⟨⟨e', b'⟩, k'⟩ h
    obtain ⟨rfl, hb⟩ := G.strip_injective e e' _ (hpar b _ (hqI e k)) _ (hpar b' _ (hqI e' k')) h
    obtain ⟨hb, hk⟩ := Prod.ext_iff.1 hb
    obtain rfl := (hq e).injective hk
    obtain rfl : b = b' := by cases b <;> cases b' <;> simp at hb ⊢
    rfl
  let path : (Σ h : Fin nE × Bool, Fin (colour h.1)) → ℝ → F := fun i u =>
    G.strip i.1.1
      (if i.1.2 then 1 else 0, (1 - u) * q i.1.1 i.2 + u * cableCentre (colour i.1.1) i.2)
  let π : F → ℝ → F := fun x u => if h : ∃ i, p₀ i = x then path h.choose u else x
  have hπeq : ∀ i u, π (p₀ i) u = path i u := fun i u => by
    have h : ∃ j, p₀ j = p₀ i := ⟨i, rfl⟩
    simp only [π, dif_pos h, hp₀i h.choose_spec]
  have hπ1 : ∀ i, π (p₀ i) 1 = G.endPoint colour i.1.1 i.1.2 i.2 := fun i => by
    simp [hπeq, path, endPoint]
  have hmarkedV : ∀ v, G'.vertexPoints colour v = p₀ '' {i | G.ends i.1.1 i.1.2 = v} := by
    intro v
    ext x
    constructor
    · rintro ⟨⟨e, b⟩, hh, k, rfl⟩
      refine ⟨⟨(e, xor b (rev e)), (σ e).symm k⟩, ?_, ?_⟩
      · exact (hends e b).symm.trans (Finset.mem_filter.1 hh).2
      · rw [hp₀]; simp
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(i.1.1, xor i.1.2 (rev i.1.1)), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        σ i.1.1 i.2, (hp₀ i).symm⟩
      rw [hends, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact hi
  let idx : ∀ e, Fin (colour e) ⊕ Fin (colour e) → Σ h : Fin nE × Bool, Fin (colour h.1) :=
    fun e => Sum.elim (fun k => ⟨(e, false), k⟩) fun k => ⟨(e, true), k⟩
  have hidx : ∀ e i, G'.diagramPoint colour e
      ((bif rev e then Sum.swap else id) (Sum.map (σ e) (σ e) i)) = p₀ (idx e i) := by
    intro e i
    rw [hp₀]
    rcases i with k | k <;> cases hr : rev e <;> simp [idx, diagramPoint, hr] <;> rfl
  have hmarkedE : ∀ e, range (G'.diagramPoint colour e) = p₀ '' range (idx e) := by
    intro e
    rw [← range_comp, show p₀ ∘ idx e = G'.diagramPoint colour e ∘
      ((bif rev e then Sum.swap else id) ∘ Sum.map (σ e) (σ e)) from
        funext fun i => (hidx e i).symm]
    refine (Function.Surjective.range_comp ?_ _).symm
    refine Function.Surjective.comp ?_ ((σ e).surjective.sumMap (σ e).surjective)
    cases rev e
    · exact Function.surjective_id
    · exact Function.Surjective.of_comp (g := Sum.swap) fun x => ⟨x, Sum.swap_swap x⟩
  let X : Fin nV ⊕ Fin nE → Set (Σ h : Fin nE × Bool, Fin (colour h.1)) := fun c =>
    c.elim (fun v => {i | G.ends i.1.1 i.1.2 = v}) fun e => range (idx e)
  have hP : ∀ c : Fin nV ⊕ Fin nE,
      c.elim (G'.vertexPoints colour) (fun e => range (G'.diagramPoint colour e)) = p₀ '' X c := by
    rintro (v | e)
    · exact hmarkedV v
    · exact hmarkedE e
  have hP1 : ∀ c : Fin nV ⊕ Fin nE,
      c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) =
        (fun i => G.endPoint colour i.1.1 i.1.2 i.2) '' X c := by
    rintro (v | e) <;> ext x
    · exact ⟨fun ⟨h, hh, k, hk⟩ => ⟨⟨h, k⟩, (Finset.mem_filter.1 hh).2, hk⟩,
        fun ⟨i, hi, hx⟩ => ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, i.2, hx⟩⟩
    · constructor
      · rintro ⟨(k | k), rfl⟩
        · exact ⟨_, ⟨Sum.inl k, rfl⟩, rfl⟩
        · exact ⟨_, ⟨Sum.inr k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨(k | k), rfl⟩, rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr k, rfl⟩
  refine exists_homotopy_of_cells hγ' hγp' hγi' hγ hγp hγi hγC' hγC (K₀ := K₀) (K := K) hφ hinj
    himg hK₀ (fun c => by rcases c with v | e; exacts [hdisc v, hstrip e]) (π := π) ?_
    (P' := fun c => c.elim (G.vertexPoints colour) fun e => range (G.diagramPoint colour e)) ?_ ?_
    finite_marked (fun c p hp => exists_other_cell c hp)
    (subset_iUnion_cells_of_isState hC') (subset_iUnion_cells_of_isState hC)
    (marked_subset_of_isState hC') (marked_subset_of_isState hC)
    (inter_cells_subset_of_isState hC') (inter_cells_subset_of_isState hC)
    (exists_pair_of_isState hC') (exists_pair_of_isState hC) ?_
  · intro c x hx
    rw [hP c] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [show π (p₀ i) = path i from funext (hπeq i)]
    have hm : ∀ u ∈ Icc (0 : ℝ) 1,
        (1 - u) * q i.1.1 i.2 + u * cableCentre (colour i.1.1) i.2 ∈ Icc (-1 : ℝ) 1 := fun u hu =>
      convex_Icc (-1 : ℝ) 1 (hqI _ i.2) (hc i.2) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    refine ⟨?_, fun u hu => ?_, by simp [path, p₀]⟩
    · exact (G.contMDiffOn_strip _).continuousOn.comp (by fun_prop) fun u hu =>
        hpar i.1.2 _ (hm u hu)
    · rcases c with v | e
      · have := G.strip_end_mem_disc i.1.1 i.1.2 (hm u hu)
        rwa [show G.ends i.1.1 i.1.2 = v from hi] at this
      · obtain ⟨(k | k), rfl⟩ := hi <;> exact mem_image_of_mem _ (hpar _ _ (hm u hu))
  · intro c
    rw [hP c, hP1 c, image_image]
    exact image_congr fun i _ => hπ1 i
  · intro x hx y hy he
    obtain ⟨c, hc'⟩ := mem_iUnion.1 hx
    rw [hP c] at hc'
    obtain ⟨i, -, rfl⟩ := hc'
    obtain ⟨c', hc''⟩ := mem_iUnion.1 hy
    rw [hP c'] at hc''
    obtain ⟨j, -, rfl⟩ := hc''
    simp only [hπ1] at he
    obtain ⟨h1, h2⟩ := (G.endPoint_eq_iff colour).1 he
    obtain ⟨⟨e, b⟩, k⟩ := i
    obtain ⟨⟨e', b'⟩, k'⟩ := j
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain rfl : k = k' := Fin.ext h2
    rfl
  · rintro (v | e) x hx
    · change x ∈ G'.vertexPoints colour v at hx
      rw [hmarkedV] at hx
      obtain ⟨⟨⟨e, b⟩, k⟩, hi, rfl⟩ := hx
      obtain ⟨ψ, hψ, hψi, hψim, hψd⟩ := G.exists_disc_param v
      obtain ⟨u, hu, hkinj, hcon, harg, hθi⟩ := G.exists_vertex_key colour hψ hψi hψim hψd
      obtain ⟨f, hff, hf1, hf2, hfc⟩ := exists_partner hC hL hψ hψi hψim.superset
        (G.norm_endPoint_eq_one colour hψim hψd) hu (fun _ => rfl) hkinj
      -- the ends at the vertex in the two graphs correspond
      have hmem : ∀ h, h ∈ G.halfEdges v ↔ (h.1, xor h.2 (rev h.1)) ∈ G'.halfEdges v := fun h => by
        simp [halfEdges, hends]
      let ε : (Σ h : G.halfEdges v, Fin (colour h.1.1)) →
          Σ h : G'.halfEdges v, Fin (colour h.1.1) := fun i =>
        ⟨⟨(i.1.1.1, xor i.1.1.2 (rev i.1.1.1)), (hmem i.1.1).1 i.1.2⟩, σ i.1.1.1 i.2⟩
      have hεb : Function.Bijective ε := by
        refine ⟨?_, fun i => ?_⟩
        · rintro ⟨⟨⟨e, b⟩, h⟩, k⟩ ⟨⟨⟨e', b'⟩, h'⟩, k'⟩ he
          have h1 := congrArg (fun j => j.1.1) he
          simp only [ε, Prod.mk.injEq] at h1
          obtain ⟨rfl, hb⟩ := h1
          obtain rfl : b = b' := by simpa using hb
          simp only [ε, Sigma.mk.injEq, heq_eq_eq, true_and] at he
          rw [(σ e).injective he]
        · obtain ⟨⟨⟨e, b⟩, h⟩, k⟩ := i
          refine ⟨⟨⟨(e, xor b (rev e)), (hmem _).2 (by simpa [Bool.xor_assoc] using h)⟩,
            (σ e).symm k⟩, ?_⟩
          refine Sigma.ext (Subtype.ext (by simp [ε])) ?_
          simp [ε]
      let ε' := Equiv.ofBijective ε hεb
      have hεp : ∀ i, G'.endPoint colour (ε i).1.1.1 (ε i).1.1.2 (ε i).2 = p₀ ⟨i.1.1, i.2⟩ :=
        fun i => (hp₀ ⟨i.1.1, i.2⟩).symm
      have hG'n : ∀ i : Σ h : G'.halfEdges v, Fin (colour h.1.1),
          ‖Function.invFunOn ψ (closedBall 0 1)
            (G'.endPoint colour i.1.1.1 i.1.1.2 i.2)‖ = 1 := by
        intro i
        obtain ⟨j, rfl⟩ := hεb.2 i
        rw [hεp]
        have h3 := G.strip_end_mem_disc j.1.1.1 j.1.1.2 (hqI j.1.1.1 j.2)
        rw [(Finset.mem_filter.1 j.1.2).2] at h3
        exact G.norm_invFunOn_eq_one hψim hψd h3 (mem_image_of_mem _ (hpar _ _ (hqI _ j.2)))
      let key' : (Σ h : G'.halfEdges v, Fin (colour h.1.1)) → ℝ := fun i =>
        (u * Function.invFunOn ψ (closedBall 0 1) (G'.endPoint colour i.1.1.1 i.1.1.2 i.2)).arg
      have hord : ∀ i j, i ≠ j → 0 <
          ((u * Function.invFunOn ψ (closedBall 0 1)
              (G.endPoint colour i.1.1.1 i.1.1.2 i.2)).arg -
            (u * Function.invFunOn ψ (closedBall 0 1)
              (G.endPoint colour j.1.1.1 j.1.1.2 j.2)).arg) * (key' (ε i) - key' (ε j)) :=
        fun i j hij => by
          simp only [key', hεp]
          exact G.mul_pos_sub_key harg hθi hq hqI hij
      have hk'inj : Function.Injective key' := fun i j h => by
        obtain ⟨i, rfl⟩ := hεb.2 i
        obtain ⟨j, rfl⟩ := hεb.2 j
        by_contra hne
        have := hord i j fun he => hne (congrArg ε he)
        rw [h, sub_self, mul_zero] at this
        exact lt_irrefl 0 this
      obtain ⟨f', hff', hf1', hf2', hfc'⟩ := exists_partner hC' hL' hψ hψi
        ((hdisc v).trans hψim.superset) (fun h hh k => hG'n ⟨⟨h, hh⟩, k⟩) hu
        (fun _ => rfl) hk'inj
      -- they are paired alike
      have hfε : ∀ i, f' (ε i) = ε (f i) := by
        have h : f = fun i => ε'.symm (f' (ε i)) := by
          refine noncrossing_matching_unique (grp := Sigma.fst) hkinj hcon exists_fst_eq_of_four
            hff hf1 hfc (fun i => ?_) (fun i he => hf1' (ε i) ?_) fun a c hca hcfa => ?_
          · show ε'.symm (f' (ε' (ε'.symm (f' (ε i))))) = i
            rw [Equiv.apply_symm_apply, hff']
            exact ε'.symm_apply_apply i
          · obtain ⟨⟨⟨⟨e, b⟩, h⟩, k⟩, hj⟩ := hεb.2 (f' (ε i))
            rw [← hj, show ε'.symm (ε ⟨⟨(e, b), h⟩, k⟩) = ⟨⟨(e, b), h⟩, k⟩ from
              ε'.symm_apply_apply _] at he
            rw [← hj]
            refine Subtype.ext ?_
            simp only [ε, ← he]
          · have hεs : ∀ j, ε (ε'.symm j) = j := ε'.apply_symm_apply
            have hca' : ε c ≠ ε a := hεb.1.ne hca
            have hcfa' : ε c ≠ f' (ε a) := fun he => hcfa (by rw [← he]; exact
              (ε'.symm_apply_apply c).symm)
            have h0 := hfc' (ε a) (ε c) hca' hcfa'
            have hne1 : ε'.symm (f' (ε c)) ≠ a := fun he => hcfa' (by
              rw [← he, hεs, hff'])
            have hne2 : ε'.symm (f' (ε c)) ≠ ε'.symm (f' (ε a)) := fun he => hca' (by
              have := congrArg f' (ε'.symm.injective he)
              rwa [hff', hff'] at this)
            have e1 := hord c a hca
            have e2 := hord c _ hcfa
            have e3 := hord _ a hne1
            have e4 := hord _ _ hne2
            simp only [hεs] at e2 e3 e4
            have hall := mul_pos (mul_pos e1 e2) (mul_pos e3 e4)
            refine pos_of_mul_pos_left (lt_of_lt_of_eq hall (by ring)) h0.le
        intro i
        rw [congrFun h i]
        exact (ε'.apply_symm_apply _).symm
      obtain ⟨i, hix⟩ : ∃ i : Σ h : G.halfEdges v, Fin (colour h.1.1),
          (⟨i.1.1, i.2⟩ : Σ h : Fin nE × Bool, Fin (colour h.1)) = ⟨(e, b), k⟩ :=
        ⟨⟨⟨(e, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, k⟩, rfl⟩
      rw [← hix]
      have h1 := hf2' (ε i)
      rw [hfε, hεp, hεp] at h1
      show (fun p => π p 1) '' (connectedComponentIn (C' ∩ G'.disc v) (p₀ ⟨i.1.1, i.2⟩) ∩
          G'.vertexPoints colour v) =
        connectedComponentIn (C ∩ G.disc v) (π (p₀ ⟨i.1.1, i.2⟩) 1) ∩ G.vertexPoints colour v
      rw [h1, image_pair, hπ1, hπ1, hf2]
    · change x ∈ range (G'.diagramPoint colour e) at hx
      rw [hmarkedE] at hx
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
      have h1 := component_inter_eq_pair hC' e ((bif rev e then Sum.swap else id)
        (Sum.map (σ e) (σ e) i))
      rw [hD, hidx, hidx] at h1
      have hdp : ∀ j, π (p₀ (idx e j)) 1 = G.diagramPoint colour e j := by
        rintro (j | j) <;> exact hπ1 _
      show (fun p => π p 1) '' (connectedComponentIn
          (C' ∩ G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (p₀ (idx e i)) ∩
            range (G'.diagramPoint colour e)) =
        connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (π (p₀ (idx e i)) 1) ∩
          range (G.diagramPoint colour e)
      rw [h1, image_pair, hdp, hdp, component_inter_eq_pair hC]

/-- **Reparametrised graphs have the same skein element.**  `G'` has the edges of `G`, some of
them reversed, its discs lie in those of `G` and its strips are those of `G` reparametrised
across by injective continuous maps of `[-1, 1]` into itself.  It is supposed that homotopic
systems of curves have the same class. -/
theorem _root_.Skein.HomotopyInvariant.isColouredSkein_iff_of_reparam
    {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ} (hI : HomotopyInvariant o ℂ A)
    {φ : Fin nE → ℝ → ℝ}
    (hends : ∀ e b, G'.ends e b = G.ends e (xor b (rev e)))
    (hdisc : ∀ v, G'.disc v ⊆ G.disc v)
    (hφc : ∀ e, ContinuousOn (φ e) (Icc (-1) 1)) (hφi : ∀ e, InjOn (φ e) (Icc (-1) 1))
    (hφm : ∀ e, MapsTo (φ e) (Icc (-1) 1) (Icc (-1) 1))
    (hstrip : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      G'.strip e (t, s) = G.strip e (if rev e then 1 - t else t, φ e s))
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hΔ : ∀ e, ∀ j : ℕ, j < colour e →
      IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))
    (x : SkeinModule (thickenedOrientation o) ℂ A) :
    G'.IsColouredSkein o A colour x ↔ G.IsColouredSkein o A colour x := by
  classical
  -- the half-edges correspond
  have hsum : ∀ v, ∑ h ∈ G'.halfEdges v, colour h.1 = ∑ h ∈ G.halfEdges v, colour h.1 := fun v =>
    Finset.sum_nbij' (fun h => (h.1, xor h.2 (rev h.1))) (fun h => (h.1, xor h.2 (rev h.1)))
      (fun h hh => by simpa [halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h hh => by simpa [halfEdges, hends, Bool.xor_assoc] using hh)
      (fun h _ => by simp) (fun h _ => by simp)
      (fun h _ => rfl)
  have hadm' : ∀ v, ∀ h ∈ G'.halfEdges v,
      2 * colour h.1 ≤ ∑ h2 ∈ G'.halfEdges v, colour h2.1 := fun v h hh => by
    rw [hsum]
    exact hadm v (h.1, xor h.2 (rev h.1))
      (by simpa [halfEdges, hends, Bool.xor_assoc] using hh)
  have heven' : ∀ v, Even (∑ h ∈ G'.halfEdges v, colour h.1) := fun v => (hsum v).symm ▸ heven v
  -- the order of the strands on each edge
  let σ : ∀ e, Equiv.Perm (Fin (colour e)) := fun e =>
    if StrictAntiOn (φ e) (Icc (-1) 1) then Fin.revPerm else Equiv.refl _
  let q : ∀ e, Fin (colour e) → ℝ := fun e k => φ e (cableCentre (colour e) (σ e k))
  have hcI : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hq : ∀ e, StrictMono (q e) := fun e k l hkl => by
    by_cases ha : StrictAntiOn (φ e) (Icc (-1) 1)
    · simp only [q, σ, if_pos ha, Fin.revPerm_apply]
      exact ha (hcI _) (hcI _) (strictMono_cableCentre _ (Fin.rev_lt_rev.2 hkl))
    · simp only [q, σ, if_neg ha, Equiv.refl_apply]
      exact ((hφc e).strictMonoOn_of_injOn_Icc' (by norm_num) (hφi e)).resolve_right ha
        (hcI _) (hcI _) (strictMono_cableCentre _ hkl)
  have hqI : ∀ e k, q e k ∈ Icc (-1 : ℝ) 1 := fun e k => hφm e (hcI _)
  have hσ : ∀ e, ⇑(σ e) = id ∨ ⇑(σ e) = Fin.rev := fun e => by
    simp only [σ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hstrip' : ∀ e, G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro e _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    rw [hstrip e t ht s hs]
    refine mem_image_of_mem _ ⟨?_, hφm e hs⟩
    cases rev e
    · simpa using ht
    · simpa using And.intro ht.2 ht.1
  have hpt : ∀ e b k, G'.endPoint colour e (xor b (rev e)) (σ e k) =
      G.strip e (if b then 1 else 0, q e k) := fun e b k => by
    rw [endPoint, hstrip e _ (by cases xor b (rev e) <;> simp) _ (hcI _)]
    cases b <;> cases hr : rev e <;> simp [q]
  choose T hT hTc using fun e =>
    TemperleyLiebB.exists_equiv_diagram_reparam (hΔ e) (rev e) (hσ e)
  -- the elements agree
  obtain ⟨x₀, hx₀, hu₀⟩ := hI.existsUnique_isColouredSkein G colour hadm heven
  obtain ⟨x₁, hx₁, hu₁⟩ := hI.existsUnique_isColouredSkein G' colour hadm' heven'
  suffices heq : x₁ = x₀ by
    exact ⟨fun h => by rw [hu₁ x h, heq]; exact hx₀, fun h => by rw [hu₀ x h, ← heq]; exact hx₁⟩
  obtain ⟨L, hL, rfl⟩ := hx₀
  obtain ⟨L', hL', rfl⟩ := hx₁
  refine (Fintype.sum_equiv (Equiv.piCongrRight T) _ _ fun D => ?_).symm
  obtain ⟨C, hC, hCL⟩ := hL D
  obtain ⟨C', hC', hCL'⟩ := hL' (Equiv.piCongrRight T D)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦC⟩ := exists_homotopy_of_reparam G G' hends hdisc hstrip'
    hq hqI hpt (fun e i => hT e (D e) i) hC hC' hCL hCL'
  rw [← hI hCL' hCL hΦ hΦ0 hΦ1 hΦC]
  congr 1
  exact Finset.prod_congr rfl fun e _ => (hTc e (D e)).symm

end StripGraph

end Skein
