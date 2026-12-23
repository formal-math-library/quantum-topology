/-
The absolute signs of discs of two families of circles with a pair of circles appended.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedSystems
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.ImageSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckFamilies

/-!
# Absolute signs and appended pairs of circles

Two families of circles of a surface are carried holomorphically to another surface, and a circle is
appended to each of them there, such that the two new circles cross once.

## Main results

* `RefinedNotions.SignedNecks.areJoined_append`: the families are joined.
* `RefinedNotions.SignedNecks.orientsImages_append`: the signs of discs with the crossing added.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs RefinedNotions.SignedNaturality
open FloerTheory.SuturedShellSigns.PointPath hiding single
open FloerTheory.SuturedShellSigns
open Supplements.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNecks

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The torus of one circle. -/
theorem mem_torus_iff_entry {γ : Circle → S} {p : SymmetricProductSpace S 1} :
    p ∈ torus (range ∘ fun _ : Fin 1 => γ) ↔ entry p ∈ range γ := by
  refine ⟨?_, fun h => ⟨fun _ => entry p, fun _ => h, single_entry p⟩⟩
  rintro ⟨q, hq, rfl⟩
  rw [mk_eq_single, entry_single]
  exact hq 0

/-- The point of a tuple of one point depends holomorphically on it. -/
theorem mfderiv_entry_smul_I (p : SymmetricProductSpace S 1) (w : Fin 1 → ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (entry (S := S)) p (Complex.I • w : Fin 1 → ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (entry (S := S)) p w) := by
  obtain ⟨z, rfl⟩ : ∃ z : S, PointPath.single z = p := ⟨entry p, single_entry p⟩
  have h1 : ∀ a : ℂ, (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (entry (S := S))
      (PointPath.single z) (singleDeriv z a)) = a := fun a => by
    have h2 := (HasMFDerivAt.comp (f := PointPath.single) z
      ((singleDiffeo (S := S)).symm.mdifferentiable (by simp) (PointPath.single z)).hasMFDerivAt
      ((singleDiffeo (S := S)).mdifferentiable (by simp) z).hasMFDerivAt).mfderiv
    rw [show ⇑(singleDiffeo (S := S)).symm ∘ PointPath.single = id from funext entry_single,
      mfderiv_id] at h2
    exact (DFunLike.congr_fun h2 a).symm
  obtain ⟨a, rfl⟩ : ∃ a, singleDeriv z a = w :=
    ((singleDiffeo (S := S)).mfderivToContinuousLinearEquiv (by simp) z).surjective w
  rw [← singleDeriv_mul_I, h1, h1]

end Point

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

omit [RiemannSurface S] [Nonempty S] in
/-- Two families of circles that cross. -/
theorem areCrossing_pair {a b : Fin d → Circle → S} (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
    (hab : Crosses a b) : AreCrossing ![a, b] where
  isSmoothFamily := Fin.forall_fin_two.2 ⟨ha, hb⟩
  crosses := Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun _ => hab⟩,
      Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  disjoint i j l hij hjl := by omega

omit [RiemannSurface S] [Nonempty S] in
/-- One circle of a family. -/
theorem isSmoothFamily_single {a : Fin d → Circle → S} (ha : IsSmoothFamily a) (k : Fin d) :
    IsSmoothFamily fun _ : Fin 1 => a k :=
  ⟨⟨fun _ => ha.1.injective k, fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => ha.1.contMDiff k, fun _ => ha.1.velocity_ne_zero k⟩, fun _ => ha.2 k⟩

variable {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Circle → S}
  {a' b' : Fin (d + 1) → Circle → S'} (h : IsAppendedPair e W A B c a b a' b')
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b) (ha' : IsSmoothFamily a')
  (hb' : IsSmoothFamily b') (hab' : Crosses a' b') (hae : ∀ k, a' k.castSucc = e ∘ a k)
  (hbe : ∀ k, b' k.castSucc = e ∘ b k)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The last circle is the new one. -/
theorem range_last_eq {γ : Fin d → Circle → S} {γ' : Fin (d + 1) → Circle → S'} {Z : Set S'}
    (hγ : IsCurveFamily γ') (hγe : ∀ k, γ' k.castSucc = e ∘ γ k)
    (hr : range (range ∘ γ') = insert Z (range fun i => e '' range (γ i))) :
    range (γ' (Fin.last d)) = Z := by
  have h1 : range (γ' (Fin.last d)) ∈ insert Z (range fun i => e '' range (γ i)) :=
    hr ▸ mem_range_self (f := range ∘ γ') (Fin.last d)
  refine h1.resolve_right ?_
  rintro ⟨i, hi : e '' range (γ i) = _⟩
  have h2 := hγ.disjoint (Fin.castSucc_lt_last i).ne
  rw [Function.onFun, Function.comp_apply, Function.comp_apply, hγe, range_comp, hi,
    disjoint_self] at h2
  exact (range_nonempty _).ne_empty h2

include h ha hb hab ha' hb' hab' hae hbe

/-- **The families are joined** with the new circles last. -/
theorem areJoined_append :
    AreJoined e id (fun q => gluePoint e (q.1, entry q.2)) ![a, b]
      ![fun _ : Fin 1 => a' (Fin.last d), fun _ => b' (Fin.last d)] ![a', b'] := by
  have hA := range_last_eq ha'.1 hae h.lower_eq
  have hB := range_last_eq hb'.1 hbe h.upper_eq
  have hj : ∀ {γ : Fin d → Circle → S} {γ' : Fin (d + 1) → Circle → S'},
      (∀ k, γ' k.castSucc = e ∘ γ k) → (∀ i, range (γ i) ⊆ e.source) →
        IsJoinedFamily e id γ (fun _ : Fin 1 => γ' (Fin.last d)) γ' := fun hγ hs =>
    ⟨fun k s => congrFun (hγ k) s, fun _ => rfl, fun k s => (h.contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds (hs k (mem_range_self s)))).mdifferentiableAt (by simp),
      fun _ => mdifferentiableAt_id⟩
  have key : ∀ {x : SymmetricProductSpace S d} {p : SymmetricProductSpace S' 1},
      (x, entry p) ∈ piece d e W → MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ))
        𝓘(ℝ, Fin (d + 1) → ℂ) (fun q => gluePoint e (q.1, entry q.2)) (x, p) ∧
          IsComplexAt d (d + 1) (fun q => gluePoint e (q.1, entry q.2)) (x, p) := fun {x p} hq => by
    have hP := (hasMFDerivAt_fst (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin 1 → ℂ)) (x, p)).prodMk
      (HasMFDerivAt.comp (f := Prod.snd) (x, p)
        ((singleDiffeo (S := S')).symm.mdifferentiable (by simp) p).hasMFDerivAt
        (hasMFDerivAt_snd (x, p)))
    have hG := HasMFDerivAt.comp (x, p) ((contMDiffAt_gluePoint h.contMDiffOn h.contMDiffOn_symm
      hq).mdifferentiableAt (by simp)).hasMFDerivAt hP
    refine ⟨hG.mdifferentiableAt, fun v w => ?_⟩
    have hd := ContinuousLinearMap.ext_iff.1 hG.mfderiv
    refine (hd (Complex.I • v, Complex.I • w)).trans
      (Eq.trans ?_ (congrArg (Complex.I • ·) (hd (v, w)).symm))
    refine Eq.trans ?_ (mfderiv_gluePoint_smul_I h.contMDiffOn h.contMDiffOn_symm hq v
      (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (entry (S := S')) p w))
    rw [← mfderiv_entry_smul_I]
    rfl
  refine ⟨areCrossing_pair ha hb hab, areCrossing_pair (isSmoothFamily_single ha' _)
    (isSmoothFamily_single hb' _) fun _ _ => hab' _ _, areCrossing_pair ha' hb' hab',
    Fin.forall_fin_two.2 ⟨hj hae h.lower_source, hj hbe h.upper_source⟩, ?_, ?_, ?_, ?_⟩
  · have hm : ∀ {γ : Fin d → Circle → S} {γ' : Fin (d + 1) → Circle → S'},
        (∀ k, γ' k.castSucc = e ∘ γ k) → ∀ (σ : Fin d → Circle) (τ : Fin 1 → Circle),
          gluePoint e (SymmetricProductSpace.mk fun k => γ k (σ k),
            entry (SymmetricProductSpace.mk fun k : Fin 1 => γ' (Fin.last d) (τ k))) =
            SymmetricProductSpace.mk fun k => γ' k ((Fin.snoc σ (τ 0) : Fin (d + 1) → Circle) k) :=
      fun hγ σ τ => gluePoint_mk_eq
        (fun k => (congrArg _ (Fin.snoc_castSucc _ _ _)).trans (congrFun (hγ k) _))
        ((congrArg _ (Fin.snoc_last _ _)).trans (by rw [mk_eq_single, entry_single]))
    exact Fin.forall_fin_two.2 ⟨hm hae, hm hbe⟩
  · exact Fin.forall_fin_two.2 ⟨fun x hx p hp => (key (mem_piece_of_mem_torus h.lower_source hx
      (h.lower_new (hA ▸ mem_torus_iff_entry.1 hp)))).1, fun x hx p hp => (key
        (mem_piece_of_mem_torus h.upper_source hx
          (h.upper_new (hB ▸ mem_torus_iff_entry.1 hp)))).1⟩
  · exact Fin.forall_fin_two.2 ⟨fun x hx p hp => (key (mem_piece_of_mem_torus h.lower_source hx
      (h.lower_new (hA ▸ mem_torus_iff_entry.1 hp)))).2, fun x hx p hp => (key
        (mem_piece_of_mem_torus h.upper_source hx
          (h.upper_new (hB ▸ mem_torus_iff_entry.1 hp)))).2⟩
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      revert i j
      decide
    show torus (range ∘ a') ∩ torus (range ∘ b') ⊆ _
    rw [torus_eq_cons ha'.1 h.lower_eq, torus_eq_cons hb'.1 h.upper_eq,
      torus_cons_inter_prod h.disjoint h.lower_source h.upper_source h.lower_new h.upper_new]
    rintro _ ⟨⟨x, p⟩, ⟨hx, hpA, hpB⟩, rfl⟩
    refine ⟨(x, PointPath.single p), ⟨hx, ?_, ?_⟩, ?_⟩
    · refine mem_torus_iff_entry.2 ?_
      rwa [entry_single, hA]
    · refine mem_torus_iff_entry.2 ?_
      rwa [entry_single, hB]
    · show gluePoint e (x, entry (PointPath.single p)) = _
      rw [entry_single]

/-- **Images with the crossing added**: with the new circles last, the absolute orientations orient
them as the discs, up to the signs of the last angles. -/
theorem orientsImages_append [NeZero d]
    {F : SymmetricProductSpace S d → SymmetricProductSpace S' (d + 1)}
    (hF : ∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∈ e.source) →
      SymmetricProductSpace.points (F x) = c ::ₘ (SymmetricProductSpace.points x).map e)
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexStructurePath (d := d) (SymmetricProductSpace S d)))
    (hI' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b'))
      (complexStructurePath (d := d + 1) (SymmetricProductSpace S' (d + 1)))) :
    OrientsImages F (complexStructurePath _) (complexStructurePath _)
      (changeAtGenerators (discOrientation ha hb hab) fun x =>
        lastSign (crossingFrame a' b' (F x)).1) (discOrientation ha' hb' hab') := by
  have hJ := areJoined_append h ha hb hab ha' hb' hab' hae hbe
  have hA := range_last_eq ha'.1 hae h.lower_eq
  have hB := range_last_eq hb'.1 hbe h.upper_eq
  have hc : c ∈ A ∧ c ∈ B := Set.mem_inter_iff _ _ _ |>.1 (h.inter_eq ▸ mem_singleton c)
  have hα := torus_subset h.lower_source
  have hβ := torus_subset h.upper_source
  have hFe := eqOn_gluePoint hF
  have h1 := hJ.orientsImages (i := 0) (j := 1) (by decide) (q := PointPath.single c)
    ⟨mem_torus_iff_entry.2 (by rw [entry_single, hA]; exact hc.1),
      mem_torus_iff_entry.2 (by rw [entry_single, hB]; exact hc.2)⟩ (fun x hx => by
        simp only [entry_single]
        exact (contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm
          (mem_piece_of_mem_torus h.lower_source hx.1 (h.lower_new hc.1))).1) hI hI'
  simp only [entry_single] at h1
  refine fun x y x' y' hx hy φ φ' κ r r' b hr hr' him hs hb hb' => ?_
  have hx1 : gluePoint e (x, c) = F x := hFe (hα x.2.1)
  have hy1 : gluePoint e (y, c) = F y := hFe (hα y.2.1)
  refine (h1 x y x' y' (hx1.trans hx) (hy1.trans hy) φ φ' κ r r' b hr hr' (him.congr
    (SymmetricProductSpace.isOpen_setOf_forall_mem e.open_source) hα hβ hFe.symm hr) hs hb
    hb').trans ?_
  show ((lastSign _ * lastSign _ : ℤˣ) : ℤ) * _ = ((_ * _ : ℤˣ) : ℤ) * _
  rw [hx1, hy1]
  rfl

end RefinedNotions.SignedNecks

end
