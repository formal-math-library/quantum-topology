import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.FramingTurn
import Canon.Lemmas.Skein.SLnCut.LiftsTransverseDefs

/-!
# General position of a web with respect to a wall

Every web is isotopic to a web with a drawing transverse to a given wall: a slide across the wall
makes the crossings transverse, a vertical shear gives them different heights, and a homotopy of
the framing makes it upward vertical at the finitely many crossings.

## Main results

* `Skein.SLnCut.exists_isotopic_isTransverseDrawing`: general position.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Module

noncomputable section

namespace Skein

namespace SLnCut

open KRel

/-- Two planes do not cover a space of dimension three. -/
theorem exists_linearIndependent_cons {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (hX : finrank ℝ X = 3) {a b c : X}
    (hab : LinearIndependent ℝ ![a, b]) (hac : LinearIndependent ℝ ![a, c]) :
    ∃ w, LinearIndependent ℝ ![w, a, b] ∧ LinearIndependent ℝ ![w, a, c] := by
  have hne : ∀ {y : X}, LinearIndependent ℝ ![a, y] →
      ∃ z, z ∉ Submodule.span ℝ (range ![a, y]) := fun {y} hy => by
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span ℝ (range ![a, y]) = ⊤ := eq_top_iff.2 fun z _ => hcon z
    have h2 := finrank_span_eq_card hy
    rw [htop, finrank_top, hX, Fintype.card_fin] at h2
    omega
  obtain ⟨p, hp⟩ := hne hab
  obtain ⟨q, hq⟩ := hne hac
  suffices h : ∃ w, w ∉ Submodule.span ℝ (range ![a, b]) ∧ w ∉ Submodule.span ℝ (range ![a, c]) by
    obtain ⟨w, h1, h2⟩ := h
    exact ⟨w, linearIndependent_finCons.2 ⟨hab, h1⟩, linearIndependent_finCons.2 ⟨hac, h2⟩⟩
  by_cases hp' : p ∈ Submodule.span ℝ (range ![a, c])
  · by_cases hq' : q ∈ Submodule.span ℝ (range ![a, b])
    · exact ⟨p + q, fun h => hp ((Submodule.add_mem_iff_left _ hq').1 h),
        fun h => hq ((Submodule.add_mem_iff_right _ hp').1 h)⟩
    · exact ⟨q, hq', hq⟩
  · exact ⟨p, hp, hp'⟩

/-- Independence of three vectors only depends on the vectors. -/
theorem linearIndependent_triple_congr {X : Type*} [AddCommGroup X] [Module ℝ X]
    {a b c a' b' c' : X} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![a', b', c'] := by
  subst ha hb hc
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Where a web passes a point which is no end, it has one velocity and one framing. -/
theorem exists_velocity_framing (h : IsWebParam n c e) {p₀ : S × ℝ}
    (hp₀ : ∀ x, (endFrame e x).proj ≠ p₀)
    (hpass : (∃ i t, (c i t).proj = p₀) ∨ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p₀) :
    ∃ v f : E × ℝ, ((∃ i t, (c i t).proj = p₀ ∧
        @Eq (E × ℝ) (curveVelocity (c i) univ t) v ∧ @Eq (E × ℝ) (c i t).2 f) ∨
      ∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, (e j t).proj = p₀ ∧
        @Eq (E × ℝ) (curveVelocity (e j) (Icc 0 1) t) v ∧ @Eq (E × ℝ) (e j t).2 f) ∧
      (∀ i t, (c i t).proj = p₀ →
        @Eq (E × ℝ) (curveVelocity (c i) univ t) v ∧ @Eq (E × ℝ) (c i t).2 f) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p₀ →
        @Eq (E × ℝ) (curveVelocity (e j) (Icc 0 1) t) v ∧ @Eq (E × ℝ) (e j t).2 f := by
  have hint : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p₀ → t ∈ Ioo (0 : ℝ) 1 := by
    intro j t ht h0
    refine ⟨lt_of_le_of_ne ht.1 fun h' => hp₀ (j, false) ?_,
      lt_of_le_of_ne ht.2 fun h' => hp₀ (j, true) ?_⟩
    · simpa [endFrame, endTime, h'] using h0
    · simpa [endFrame, endTime, ← h'] using h0
  rcases hpass with ⟨i, t, h0⟩ | ⟨j, t, ht, h0⟩
  · refine ⟨_, _, .inl ⟨i, t, h0, rfl, rfl⟩, fun i' t' h0' => ?_, fun j' t' ht' h0' =>
      absurd (h0.trans h0'.symm) (h.2.2.2.1 i j' t t' ht')⟩
    obtain ⟨rfl, k, rfl⟩ := h.2.2.1 i i' t t' (h0.trans h0'.symm)
    have hper : Function.Periodic
        (fun r => ((curveVelocity (c i) univ r, (c i r).2) : (E × ℝ) × (E × ℝ))) 1 := fun r =>
      Prod.ext (curveVelocity_add_one (h.1 i).1 (h.1 i).2.1 r)
        (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
          ((h.1 i).2.1 r))
    have h2 := (hper.int_mul k) t
    rw [show t + (k : ℝ) = t + k * 1 by rw [mul_one]]
    exact Prod.mk.inj h2
  · refine ⟨_, _, .inr ⟨j, t, hint j t ht h0, h0, rfl, rfl⟩, fun i' t' h0' =>
      absurd (h0'.trans h0.symm) (h.2.2.2.1 i' j t' t ht), fun j' t' ht' h0' => ?_⟩
    rcases h.2.2.2.2.1 j j' t ht t' ht' (h0.trans h0'.symm) with ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := hint j t ht h0
      rcases h1 with h1 | h1 <;> linarith

/-- The upward vertical field of a thickened surface is continuous. -/
theorem continuous_verticalField :
    Continuous fun p : S × ℝ =>
      TotalSpace.mk' (E × ℝ) (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p ((0 : E), (1 : ℝ)) := by
  have h1 : Continuous fun x : S => (⟨x, 0⟩ : TangentBundle I S) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (IB := I) (n := 0)).continuous
  have h2 : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    ((h1.comp continuous_fst).prodMk (h2.comp continuous_snd))

variable [FiniteDimensional ℝ E] [T2Space S] {A : Set S} {W : FramedWeb I S n}
  {s : Fin nE → Bool → Fin n}

/-- Where the velocity is not vertical, the framing is turned upward vertical at one point,
without change over the rest of a finite set. -/
theorem exists_deformation_vertical (hE : finrank ℝ E = 2) (h : IsWebParam n c e)
    (hfr : W.frames = webFrames c e) (hvx : W.vertices = webVertices e)
    (hst : W.states = webStates e s) {P : Set (S × ℝ)} (hP : P.Finite) {p₀ : S × ℝ}
    (hends : ∀ x, (endFrame e x).proj ≠ p₀)
    (hpass : (∃ i t, (c i t).proj = p₀) ∨ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p₀)
    (hhor : (∀ i t, (c i t).proj = p₀ → Prod.fst (curveVelocity (c i) univ t : E × ℝ) ≠ 0) ∧
      ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj = p₀ →
        Prod.fst (curveVelocity (e j) (Icc 0 1) t : E × ℝ) ≠ 0) :
    ∃ c' : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ∃ e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), ∃ W' : FramedWeb I S n,
        IsWebParam n c' e' ∧ W'.frames = webFrames c' e' ∧ W'.vertices = webVertices e' ∧
        W'.states = webStates e' s ∧ W.Isotopic W' ∧
        (∀ i t, (c' i t).proj = (c i t).proj) ∧ (∀ j t, (e' j t).proj = (e j t).proj) ∧
        (∀ i t, (c i t).proj ∈ P \ {p₀} → c' i t = c i t) ∧
        (∀ j t, (e j t).proj ∈ P \ {p₀} → e' j t = e j t) ∧
        (∀ i t, (c i t).proj = p₀ → @Eq (E × ℝ) (c' i t).2 ((0 : E), (1 : ℝ))) ∧
        ∀ j t, (e j t).proj = p₀ → @Eq (E × ℝ) (e' j t).2 ((0 : E), (1 : ℝ)) := by
  obtain ⟨v, f, hex, hc, he⟩ := exists_velocity_framing h hends hpass
  have hvf : LinearIndependent ℝ ![v, f] := by
    rcases hex with ⟨i, t, -, rfl, rfl⟩ | ⟨j, t, ht, -, rfl, rfl⟩
    exacts [(h.1 i).1.2.2 t trivial, (h.2.1 j).1.2.2 t (Ioo_subset_Icc_self ht)]
  have hv0 : v.1 ≠ 0 := by
    rcases hex with ⟨i, t, h0, rfl, -⟩ | ⟨j, t, ht, h0, rfl, -⟩
    exacts [hhor.1 i t h0, hhor.2 j t ht h0]
  have hvk : LinearIndependent ℝ ![v, ((0 : E), (1 : ℝ))] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 : a • v.1 = 0 := by simpa using congrArg Prod.fst hab
    have ha : a = 0 := (smul_eq_zero.1 h1).resolve_right hv0
    exact ⟨ha, by simpa [ha] using congrArg Prod.snd hab⟩
  obtain ⟨w, hw1, hw2⟩ :=
    exists_linearIndependent_cons (by rw [finrank_prod, hE, finrank_self]) hvf hvk
  set τ := trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) p₀
  set Y : ∀ p : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p :=
    fun p => τ.symm p (τ ⟨p₀, w⟩).2 with hY
  have hY0 : @Eq (E × ℝ) (Y p₀) w :=
    τ.symm_apply_apply_mk (mem_baseSet_trivializationAt _ _ p₀) w
  set Q : Set (S × ℝ) := (P \ {p₀}) ∪ range fun x => (endFrame e x).proj
  have hQ : _root_.IsClosed Q := ((hP.subset sdiff_subset).union (finite_range _)).isClosed
  have hpQ : p₀ ∉ Q := by
    rintro (hp | ⟨x, hx⟩)
    exacts [hp.2 rfl, hends x hx]
  obtain ⟨c₁, e₁, W₁, h₁, hfr₁, hvx₁, hst₁, hd₁, hcp, hep, hcQ, heQ, hcY, heY⟩ :=
    FramedWeb.exists_deformation_turn h hfr hvx hst (Y := Y) τ.open_baseSet
      (mem_baseSet_trivializationAt _ _ p₀) (continuousOn_trivialization_symm p₀ _) hQ hpQ
      (fun x => .inr ⟨x, rfl⟩)
      (fun i t h0 => by
        obtain ⟨h1, h2⟩ := hc i t h0
        have h3 : @Eq (E × ℝ) (Y (c i t).proj) w := by rw [h0]; exact hY0
        exact linearIndependent_triple_congr (X := E × ℝ) h3 h1 h2 hw1)
      (fun j t ht h0 => by
        obtain ⟨h1, h2⟩ := he j t ht h0
        have h3 : @Eq (E × ℝ) (Y (e j t).proj) w := by rw [h0]; exact hY0
        exact linearIndependent_triple_congr (X := E × ℝ) h3 h1 h2 hw1)
  have hends₁ : ∀ x, (endFrame e₁ x).proj ∈ Q := fun x =>
    .inr ⟨x, (hep x.1 (endTime x.2)).symm⟩
  have hperm : LinearIndependent ℝ ![((0 : E), (1 : ℝ)), v, w] := by
    rw [show ![((0 : E), (1 : ℝ)), v, w] = ![w, v, ((0 : E), (1 : ℝ))] ∘ ![2, 1, 0] from
      funext fun i => by fin_cases i <;> rfl]
    exact hw2.comp _ (by decide)
  obtain ⟨c₂, e₂, W₂, h₂, hfr₂, hvx₂, hst₂, hd₂, hcp₂, hep₂, hcQ₂, heQ₂, hcY₂, heY₂⟩ :=
    FramedWeb.exists_deformation_turn h₁ hfr₁ hvx₁ hst₁
      (Y := fun _ => (((0 : E), (1 : ℝ)) : E × ℝ)) isOpen_univ (mem_univ p₀)
      continuous_verticalField.continuousOn hQ hpQ hends₁
      (fun i t h0 => by
        have h1 : @Eq (E × ℝ) (curveVelocity (c₁ i) univ t) v :=
          (curveVelocity_congr (mem_univ t) fun r _ => hcp i r).trans
            (hc i t ((hcp i t).symm.trans h0)).1
        have h2 : @Eq (E × ℝ) (c₁ i t).2 w := by
          rw [hcY i t ((hcp i t).symm.trans h0)]
          rw [← hY0, (hcp i t).symm.trans h0]
        exact linearIndependent_triple_congr (X := E × ℝ) rfl h1 h2 hperm)
      (fun j t ht h0 => by
        have h1 : @Eq (E × ℝ) (curveVelocity (e₁ j) (Icc 0 1) t) v :=
          (curveVelocity_congr ht fun r _ => hep j r).trans
            (he j t ht ((hep j t).symm.trans h0)).1
        have h2 : @Eq (E × ℝ) (e₁ j t).2 w := by
          rw [heY j t ((hep j t).symm.trans h0)]
          rw [← hY0, (hep j t).symm.trans h0]
        exact linearIndependent_triple_congr (X := E × ℝ) rfl h1 h2 hperm)
  refine ⟨c₂, e₂, W₂, h₂, hfr₂, hvx₂, hst₂, .trans _ _ _ (.rel _ _ hd₁) (.rel _ _ hd₂),
    fun i t => (hcp₂ i t).trans (hcp i t), fun j t => (hep₂ j t).trans (hep j t),
    fun i t hp => (hcQ₂ i t (by rw [hcp]; exact .inl hp)).trans (hcQ i t (.inl hp)),
    fun j t hp => (heQ₂ j t (by rw [hep]; exact .inl hp)).trans (heQ j t (.inl hp)),
    fun i t hp => ?_, fun j t hp => ?_⟩
  · rw [hcY₂ i t ((hcp i t).trans hp)]
  · rw [heY₂ j t ((hep j t).trans hp)]

/-- **General position.**  A web is isotopic to one with a drawing transverse to a wall. -/
theorem exists_isotopic_isTransverseDrawing (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hA : _root_.IsClosed A)
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) (W : FramedWeb I S n) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
      (W' : FramedWeb I S n), W.Isotopic W' ∧ IsWebParam n c e ∧ W'.frames = webFrames c e ∧
        W'.vertices = webVertices e ∧ W'.states = webStates e s ∧
        IsTransverseDrawing A c e := by
  classical
  obtain ⟨nC, nE, c, e, s, h, hfr, hvx, hst⟩ := W.exists_param
  -- transversality
  set γ : Fin nC ⊕ Fin nE → ℝ → S × ℝ :=
    Sum.elim (fun i t => (c i t).proj) fun j t => (e j t).proj
  set D : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1
  have hKc : ∀ i, IsCompact (γ (.inl i) '' univ) := fun i => by
    have hper : Function.Periodic (γ (.inl i)) 1 := fun t =>
      congrArg TotalSpace.proj ((h.1 i).2.1 t)
    rw [image_univ, ← hper.image_Icc one_pos 0, zero_add]
    exact isCompact_Icc.image_of_continuousOn ((h.1 i).1.1.continuousOn.mono (subset_univ _))
  obtain ⟨Ψ, hΨ, hΨ0, hΨfix, -, htr⟩ :=
    exists_diffeomorph_family_isTransverseOver (o := o) hA hchart (γ := γ) (D := D)
      (fun k t ht => by
        rcases k with i | j
        · exact (contMDiffOn_univ.1 (h.1 i).1.1) t
        · exact (h.2.1 j).1.1.contMDiffAt (mem_interior_iff_mem_nhds.1 ht))
      (fun k => by
        rcases k with i | j
        · simp [D]
        · refine (Set.toFinite ({0, 1} : Set ℝ)).subset ?_
          rintro t ⟨ht, hti⟩
          simp only [D, Sum.elim_inr, interior_Icc, mem_Ioo, not_and, not_lt] at ht hti
          rcases eq_or_lt_of_le ht.1 with h' | h'
          · exact .inl h'.symm
          · exact .inr (le_antisymm ht.2 (hti h')))
      (fun k => by
        rcases k with i | j
        · exact hKc i
        · exact isCompact_Icc.image_of_continuousOn (h.2.1 j).1.1.continuousOn)
      isClosed_empty (empty_disjoint A)
  obtain ⟨W₁, hd₁, hfr₁, hvx₁, hst₁⟩ :=
    FramedWeb.exists_isotopic_tangentMap h hfr hvx hst hΨ hΨ0 hΨfix
  have h₁ := h.tangentMap_diffeomorph (Ψ 1) (hΨfix 1)
  set c₁ := fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (c i t)
  set e₁ := fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) (e j t)
  have htrc : ∀ i t, (c₁ i t).proj.1 ∈ A → IsTransverseAtB I A (fun t => (c₁ i t).proj.1) t :=
    fun i t ht => by
      obtain ⟨-, e', ψ', hψ', hsrc, hd⟩ := htr (.inl i) t trivial ht trivial
      exact isTransverseAtB_of_deriv_ne_zero hψ' hsrc hd
  have hend₁ : ∀ x, (endFrame e₁ x).proj.1 ∉ A := fun x hx => by
    obtain ⟨j, b⟩ := x
    have hb : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have h' := (htr (.inr j) (endTime b) hb hx trivial).1
    simp only [D, Sum.elim_inr, interior_Icc] at h'
    cases b <;> simp [endTime] at h'
  have htre : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e₁ j t).proj.1 ∈ A →
      t ∈ Ioo (0 : ℝ) 1 ∧ IsTransverseAtB I A (fun t => (e₁ j t).proj.1) t := fun j t ht hA' => by
    obtain ⟨hint, e', ψ', hψ', hsrc, hd⟩ := htr (.inr j) t ht hA' trivial
    simp only [D, Sum.elim_inr, interior_Icc] at hint
    exact ⟨hint, isTransverseAtB_of_deriv_ne_zero hψ' hsrc hd⟩
  -- the crossings
  set P : Set (S × ℝ) := {p | p ∈ Sigma.fst '' webFrames c₁ e₁ ∧ p.1 ∈ A}
  have hPmem : ∀ p ∈ P, (∃ i t, (c₁ i t).proj = p) ∨
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e₁ j t).proj = p := fun p hp => mem_fst_webFrames_iff.1 hp.1
  have hPfin : P.Finite := finite_webPoints_over hA h₁ htrc htre
  -- distinct heights
  obtain ⟨Φ, hΦ, hΦ0, hΦfix, -, hΦv, hΦinj⟩ :=
    exists_diffeomorph_family_injOn_snd hchart hPfin (fun p hp => hp.2) isClosed_empty
      (empty_disjoint A)
  obtain ⟨W₂, hd₂, hfr₂, hvx₂, hst₂⟩ :=
    FramedWeb.exists_isotopic_tangentMap h₁ hfr₁ hvx₁ hst₁ hΦ hΦ0 hΦfix
  have h₂ := h₁.tangentMap_diffeomorph (Φ 1) (hΦfix 1)
  set c₂ := fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ 1) (c₁ i t)
  set e₂ := fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ 1) (e₁ j t)
  have hend₂ : ∀ x, (endFrame e₂ x).proj.1 ∉ A := fun x => by
    show (Φ 1 (endFrame e₁ x).proj).1 ∉ A
    rw [hΦv]
    exact hend₁ x
  have htrc₂ : ∀ i t, (c₂ i t).proj.1 ∈ A →
      IsTransverseAtB I A (fun t => (c₂ i t).proj.1) t := fun i t => by
    show (Φ 1 (c₁ i t).proj).1 ∈ A → IsTransverseAtB I A (fun t => (Φ 1 (c₁ i t).proj).1) t
    simp only [hΦv]
    exact htrc i t
  have htre₂ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e₂ j t).proj.1 ∈ A →
      t ∈ Ioo (0 : ℝ) 1 ∧ IsTransverseAtB I A (fun t => (e₂ j t).proj.1) t := fun j t ht => by
    show (Φ 1 (e₁ j t).proj).1 ∈ A →
      t ∈ Ioo (0 : ℝ) 1 ∧ IsTransverseAtB I A (fun t => (Φ 1 (e₁ j t).proj).1) t
    simp only [hΦv]
    exact htre j t ht
  -- upward framing at the crossings
  set P₂ : Set (S × ℝ) := Φ 1 '' P
  have hP₂ : ∀ p ∈ P₂, p.1 ∈ A ∧ ((∃ i t, (c₂ i t).proj = p) ∨
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e₂ j t).proj = p) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨by rw [hΦv]; exact hp.2, ?_⟩
    rcases hPmem p hp with ⟨i, t, h'⟩ | ⟨j, t, ht, h'⟩
    · exact .inl ⟨i, t, congrArg (Φ 1) h'⟩
    · exact .inr ⟨j, t, ht, congrArg (Φ 1) h'⟩
  suffices key : ∀ F : Finset (S × ℝ), (F : Set (S × ℝ)) ⊆ P₂ →
      ∃ c' : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        ∃ e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), ∃ W' : FramedWeb I S n,
          IsWebParam n c' e' ∧ W'.frames = webFrames c' e' ∧ W'.vertices = webVertices e' ∧
          W'.states = webStates e' s ∧ W.Isotopic W' ∧
          (∀ i t, (c' i t).proj = (c₂ i t).proj) ∧ (∀ j t, (e' j t).proj = (e₂ j t).proj) ∧
          (∀ i t, (c₂ i t).proj ∈ F → @Eq (E × ℝ) (c' i t).2 ((0 : E), (1 : ℝ))) ∧
          ∀ j t, (e₂ j t).proj ∈ F → @Eq (E × ℝ) (e' j t).2 ((0 : E), (1 : ℝ)) by
    obtain ⟨c', e', W', h', hfr', hvx', hst', hiso, hcp, hep, hcv, hev⟩ :=
      key (hPfin.image (Φ 1)).toFinset (by simp [P₂])
    have hmemc : ∀ i t, (c₂ i t).proj.1 ∈ A → (c₂ i t).proj ∈ P₂ := fun i t ht => by
      refine ⟨(c₁ i t).proj, ⟨⟨_, .inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos,
        rfl⟩), rfl⟩, ?_⟩, rfl⟩
      have := ht
      change (Φ 1 (c₁ i t).proj).1 ∈ A at this
      rwa [hΦv] at this
    have hmeme : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e₂ j t).proj.1 ∈ A → (e₂ j t).proj ∈ P₂ :=
      fun j t htt ht => by
      refine ⟨(e₁ j t).proj, ⟨⟨_, .inr (mem_iUnion.2 ⟨j, t, htt, 1, 1, 0, one_pos, one_pos,
        rfl⟩), rfl⟩, ?_⟩, rfl⟩
      have := ht
      change (Φ 1 (e₁ j t).proj).1 ∈ A at this
      rwa [hΦv] at this
    refine ⟨nC, nE, c', e', s, W', hiso, h', hfr', hvx', hst', ⟨fun x => ?_, fun i t ht => ?_,
      fun j t ht hA' => ?_, ?_⟩⟩
    · show (e' x.1 (endTime x.2)).proj.1 ∉ A
      rw [hep]
      exact hend₂ x
    · rw [hcp] at ht
      refine ⟨by simpa only [hcp] using htrc₂ i t ht, 0, 1, one_pos, ?_⟩
      rw [zero_smul, zero_add]
      exact hcv i t ((hPfin.image (Φ 1)).mem_toFinset.2 (hmemc i t ht))
    · rw [hep] at hA'
      refine ⟨by simpa only [hep] using (htre₂ j t (Ioo_subset_Icc_self ht) hA').2, 0, 1,
        one_pos, ?_⟩
      rw [zero_smul, zero_add]
      exact hev j t ((hPfin.image (Φ 1)).mem_toFinset.2 (hmeme j t (Ioo_subset_Icc_self ht) hA'))
    · have hin : ∀ p ∈ Sigma.fst '' webFrames c' e', p.1 ∈ A → p ∈ P₂ := by
        rintro p ⟨x, hx | hx, rfl⟩ hp <;>
          obtain ⟨i, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
        · change (c' i t).proj ∈ P₂
          change (c' i t).proj.1 ∈ A at hp
          rw [hcp] at hp ⊢
          exact hmemc i t hp
        · change (e' i t).proj ∈ P₂
          change (e' i t).proj.1 ∈ A at hp
          rw [hep] at hp ⊢
          exact hmeme i t ht hp
      intro p hp q hq hpA hqA _ hpq
      obtain ⟨a, ha, rfl⟩ := hin p hp hpA
      obtain ⟨b, hb, rfl⟩ := hin q hq hqA
      exact congrArg (Φ 1) (hΦinj ha hb hpq)
  intro F hF
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨c₂, e₂, W₂, h₂, hfr₂, hvx₂, hst₂, .trans _ _ _ (.rel _ _ hd₁) (.rel _ _ hd₂),
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | insert p F hpF ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hF
    obtain ⟨c', e', W', h', hfr', hvx', hst', hiso, hcp, hep, hcv, hev⟩ := ih hF.2
    obtain ⟨hpA, hpass⟩ := hP₂ p hF.1
    obtain ⟨c'', e'', W'', h'', hfr'', hvx'', hst'', hiso', hcp', hep', hcK, heK, hcN, heN⟩ :=
      exists_deformation_vertical hE h' hfr' hvx' hst' (P := P₂) (hPfin.image (Φ 1)) (p₀ := p)
        (fun x hx => hend₂ x (by
          show (e₂ x.1 (endTime x.2)).proj.1 ∈ A
          rw [← hep]
          exact hx ▸ hpA))
        (by simpa only [hcp, hep] using hpass)
        ⟨fun i t h0 => curveVelocity_fst_ne_zero (h'.1 i).1.1 univ_mem (by
            simpa only [hcp] using htrc₂ i t (by rw [← hcp, h0]; exact hpA)),
          fun j t ht h0 => curveVelocity_fst_ne_zero (h'.2.1 j).1.1 (Icc_mem_nhds ht.1 ht.2) (by
            simpa only [hep] using
              (htre₂ j t (Ioo_subset_Icc_self ht) (by rw [← hep, h0]; exact hpA)).2)⟩
    refine ⟨c'', e'', W'', h'', hfr'', hvx'', hst'', .trans _ _ _ hiso hiso',
      fun i t => (hcp' i t).trans (hcp i t), fun j t => (hep' j t).trans (hep j t),
      fun i t hit => ?_, fun j t hjt => ?_⟩
    · rcases Finset.mem_insert.1 hit with h0 | h0
      · exact hcN i t ((hcp i t).trans h0)
      · rw [hcK i t ⟨by rw [hcp]; exact hF.2 h0, fun h1 => hpF ?_⟩]
        · exact hcv i t h0
        · rwa [← (show (c' i t).proj = p from h1), hcp]
    · rcases Finset.mem_insert.1 hjt with h0 | h0
      · exact heN j t ((hep j t).trans h0)
      · rw [heK j t ⟨by rw [hep]; exact hF.2 h0, fun h1 => hpF ?_⟩]
        · exact hev j t h0
        · rwa [← (show (e' j t).proj = p from h1), hep]

end SLnCut

end Skein
