/-
The annuli between bands on the torus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Loop
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.DisjointSlope
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Straightening
import Mathlib.Topology.Separation.Connected

/-!
# The annuli between bands on the torus

Finitely many disjoint open bands round essential simple closed curves of the torus leave as many
annuli, one following each band, whose end circles are the sides of the bands.

## Main results

* `NormalSurfaces.AnnulusCut.exists_complementaryAnnuli`: the annuli.
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

/-- The angle of the height `x` of `n` equal steps round the circle. -/
private def height (n : ℕ) (x : ℝ) : Circle := Circle.exp (x * (2 * π / n))

private theorem height_eq_iff {n : ℕ} (hn : 0 < n) {x y : ℝ} :
    height n x = height n y ↔ ∃ m : ℤ, x = y + m * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [height, height, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (x - (y + m * n)) * (2 * π / n) = 0 := by
      field_simp at h ⊢
      rw [h]
      ring
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' (by positivity)
  · subst h
    field_simp

/-- Steps that differ by whole turns are the same step. -/
private theorem fin_eq_of_eq_add_mul {n : ℕ} {l k : Fin n} {m : ℤ}
    (h : ((l : ℕ) : ℤ) = (k : ℕ) + m * n) : l = k := by
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h' | h' | h'
    · nlinarith [l.2, k.2]
    · exact h'
    · nlinarith [l.2, k.2]
  rw [hm0, zero_mul, add_zero] at h
  exact Fin.ext (by exact_mod_cast h)

/-- Every whole height is that of one of the `n` steps. -/
private theorem exists_fin_height_eq {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∃ l : Fin n, height n m = height n l ∧ (((l : ℕ) : ℤ) : ℝ) + ((m / n : ℤ) : ℝ) * n = m := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hl : (((m % n).toNat : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg m hn'.ne')
  refine ⟨⟨(m % n).toNat, by have := Int.emod_lt_of_pos m hn'; omega⟩, ?_, ?_⟩
  · refine (height_eq_iff hn).2 ⟨m / n, ?_⟩
    rw [← Int.cast_natCast (m % (n : ℤ)).toNat, hl]
    exact_mod_cast (Int.emod_add_ediv_mul m n).symm
  · rw [hl]
    exact_mod_cast Int.emod_add_ediv_mul m n

/-- A connected set of circles at whole heights has one height. -/
private theorem exists_level {n : ℕ} (hn : 0 < n) {h : Circle → Circle} (hc : Continuous h)
    (hm : ∀ z, ∃ m : ℤ, h z = height n m) : ∃ l : Fin n, ∀ z, h z = height n l := by
  choose m hm using hm
  choose l hl using fun z => exists_fin_height_eq hn (m z)
  have hl' : ∀ z, h z = height n (l z : ℕ) := fun z => (hm z).trans (hl z).1
  refine ⟨l 1, fun z => (hl' z).trans (congrArg (fun m : Fin n => height n m) ?_)⟩
  have : (range h).Subsingleton := not_nontrivial_iff.1 fun h' =>
    IsPreconnected.infinite_of_nontrivial (isPreconnected_range hc) h'
      ((finite_range fun l : Fin n => height n l).subset
        (by rintro _ ⟨w, rfl⟩; exact ⟨l w, (hl' w).symm⟩))
  have h' := this ⟨z, rfl⟩ ⟨1, rfl⟩
  rw [hl', hl'] at h'
  obtain ⟨k, hk⟩ := (height_eq_iff hn).1 h'
  exact fin_eq_of_eq_add_mul (m := k) (by exact_mod_cast hk)

/-- The step after `l` is one higher, up to whole turns. -/
private theorem height_succ {n : ℕ} [NeZero n] (l : Fin n) (δ : ℝ) :
    height n (((l + 1 : Fin n) : ℕ) + δ) = height n ((l : ℕ) + 1 + δ) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  set d := ((l : ℕ) + 1) / n with hd
  refine (height_eq_iff (NeZero.pos n)).2 ⟨-(d : ℤ), ?_⟩
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.mod_add_div ((l : ℕ) + 1) n)
  rw [← hd] at h
  push_cast at h ⊢
  linarith

/-- The annulus that follows the step `l`, in the coordinates `Ψ`. -/
private def annulus {n : ℕ} (Ψ : Canon.Torus ≃ₜ Canon.Torus) (l : Fin n) :
    C(Circle × I, Canon.Torus) :=
  ⟨fun p => Ψ.symm (p.1, height n ((l : ℕ) + 1 / 4 + (p.2 : ℝ) / 2)), by
    simp only [height]; fun_prop⟩

private theorem annulus_eq {n : ℕ} (hn : 0 < n) (Ψ : Canon.Torus ≃ₜ Canon.Torus) {l k : Fin n}
    {u u' : Circle} {t t' : I} (h : annulus Ψ l (u, t) = annulus Ψ k (u', t')) :
    l = k ∧ u = u' ∧ t = t' := by
  obtain ⟨rfl, h'⟩ := Prod.mk.inj (Ψ.symm.injective h)
  obtain ⟨m, hm⟩ := (height_eq_iff hn).1 h'
  have hd : ((((l : ℕ) : ℤ) - (k : ℕ) - m * n : ℤ) : ℝ) = ((t' : ℝ) - t) / 2 := by
    push_cast
    linarith
  have hz : ((l : ℕ) : ℤ) - (k : ℕ) - m * n = 0 := Int.abs_lt_one_iff.1 (by
    have hlt : |((((l : ℕ) : ℤ) - (k : ℕ) - m * n : ℤ) : ℝ)| < 1 := by
      rw [hd, abs_lt]
      constructor <;> linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    exact_mod_cast hlt)
  have htt : t = t' := Subtype.ext (by rw [hz] at hd; push_cast at hd; linarith)
  exact ⟨fin_eq_of_eq_add_mul (m := m) (by linarith), rfl, htt⟩

section Levels

variable {ι : Type} {n : ℕ} {π₀ : ι ≃ Fin n} {Ψ : Canon.Torus ≃ₜ Canon.Torus}
  {j : ι × (Circle × ℝ) → Canon.Torus} {θ : ι → Circle ≃ₜ Circle} {sgn : ι → ℝ}
  (hsgn1 : ∀ i, sgn i = 1 ∨ sgn i = -1)
  (hband : ∀ i z t, |t| ≤ 1 / 4 →
    Ψ (j (i, (z, t))) = (θ i z, height n ((π₀ i : ℕ) + sgn i * t)))
include hsgn1 hband

/-- The sides of the bands in the coordinates. -/
private theorem range_side (i : ι) {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    (range fun z => j (i, (z, sgn i * δ))) =
      range fun u => Ψ.symm (u, height n ((π₀ i : ℕ) + δ)) := by
  rw [← (θ i).surjective.range_comp (fun u => Ψ.symm (u, height n ((π₀ i : ℕ) + δ)))]
  refine congrArg range (funext fun z => (Ψ.symm_apply_eq.2 ?_).symm)
  rw [hband i z _ (by rcases hsgn1 i with h | h <;> simpa [h] using hδ), ← mul_assoc,
    show sgn i * sgn i = 1 by rcases hsgn1 i with h | h <;> simp [h], one_mul]

/-- The annuli are what the open bands leave. -/
private theorem iUnion_range_annulus [NeZero n] :
    ⋃ i, range (annulus Ψ (π₀ i)) = (j '' {q | |q.2.2| < 1 / 4})ᶜ := by
  have hn0 : 0 < n := NeZero.pos n
  have hsq : ∀ i, sgn i * sgn i = 1 := fun i => by rcases hsgn1 i with h | h <;> simp [h]
  let next : ι ≃ ι := π₀.trans ((Equiv.addRight 1).trans π₀.symm)
  have hnext : ∀ i, π₀ (next i) = π₀ i + 1 := fun i => π₀.apply_symm_apply _
  refine Subset.antisymm (iUnion_subset fun i => ?_) fun y hy => ?_
  · rintro _ ⟨⟨u, t⟩, rfl⟩ ⟨⟨k, z, s⟩, hs : |s| < 1 / 4, hjs⟩
    have h1 := (congrArg Ψ hjs).trans (Ψ.apply_symm_apply _)
    rw [hband k z s hs.le] at h1
    obtain ⟨m, hm⟩ := (height_eq_iff hn0).1 (congrArg Prod.snd h1)
    have hst : |sgn k * s| < 1 / 4 := by rcases hsgn1 k with h | h <;> simpa [h] using hs
    set d : ℤ := (π₀ k : ℕ) - (π₀ i : ℕ) - m * n
    have hd : (d : ℝ) = 1 / 4 + (t : ℝ) / 2 - sgn k * s := by simp only [d]; push_cast; linarith
    have h0 : (0 : ℝ) < d := by rw [hd]; linarith [(abs_lt.1 hst).2, t.2.1]
    have h1' : (d : ℝ) < 1 := by rw [hd]; linarith [(abs_lt.1 hst).1, t.2.2]
    have : (0 : ℤ) < d := by exact_mod_cast h0
    have : d < (1 : ℤ) := by exact_mod_cast h1'
    omega
  · obtain ⟨⟨u, v⟩, rfl⟩ := Ψ.symm.surjective y
    obtain ⟨a, rfl⟩ := Circle.exp_surjective v
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm0 : (0 : ℤ) < n := by exact_mod_cast hn0
    set x : ℝ := a / (2 * π / n) with hx
    have hax : Circle.exp a = height n x := by
      rw [height, hx, div_mul_cancel₀ _ (by positivity)]
    rw [hax] at hy ⊢
    obtain ⟨l, -, hl⟩ := exists_fin_height_eq hn0 ⌊x⌋
    obtain ⟨i, rfl⟩ := π₀.surjective l
    have hxi : height n x = height n ((π₀ i : ℕ) + (x - ⌊x⌋)) := by
      refine (height_eq_iff hn0).2 ⟨⌊x⌋ / n, ?_⟩
      push_cast at hl
      linarith
    set f := x - ⌊x⌋ with hf
    have hf0 : 0 ≤ f := sub_nonneg.2 (Int.floor_le x)
    have hf1 : f < 1 := by rw [hf]; linarith [Int.lt_floor_add_one x]
    by_contra hno
    rw [hxi] at hy hno
    by_cases hlow : f < 1 / 4
    · obtain ⟨z, hz⟩ := (θ i).surjective u
      refine hy ⟨(i, (z, sgn i * f)), ?_, (Ψ.symm_apply_eq.2 ?_).symm⟩
      · show |sgn i * f| < 1 / 4
        rcases hsgn1 i with h | h <;> simpa [h, abs_of_nonneg hf0] using hlow
      · rw [hband i z _ (by rcases hsgn1 i with h | h <;>
          simpa [h, abs_of_nonneg hf0] using hlow.le), ← mul_assoc, hsq, one_mul, hz]
    by_cases hhigh : 3 / 4 < f
    · obtain ⟨z, hz⟩ := (θ (next i)).surjective u
      have habs : |f - 1| < 1 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
      refine hy ⟨(next i, (z, sgn (next i) * (f - 1))), ?_, (Ψ.symm_apply_eq.2 ?_).symm⟩
      · show |sgn (next i) * (f - 1)| < 1 / 4
        rcases hsgn1 (next i) with h | h <;> rw [h, abs_mul] <;> simpa using habs
      · rw [hband (next i) z _ (by rcases hsgn1 (next i) with h | h <;> rw [h, abs_mul] <;>
          simpa using habs.le), ← mul_assoc, hsq, one_mul, hz, hnext, height_succ,
          add_assoc (((π₀ i : ℕ) : ℝ)), add_sub_cancel]
    refine hno (mem_iUnion.2 ⟨i, (u, ⟨2 * f - 1 / 2, by constructor <;> linarith⟩), ?_⟩)
    show Ψ.symm (u, height n _) = _
    congr 3
    ring

end Levels

/-- Coordinates in which all of finitely many disjoint essential curves are horizontal classes. -/
private theorem exists_horizontal {ι : Type} [Nonempty ι] (core : ι → C(Circle, Canon.Torus))
    (hci : ∀ i, Injective (core i)) (hcd : ∀ i k z w, core i z = core k w → i = k)
    (hn : ∀ i, ¬ (core i).Nullhomotopic) :
    ∃ φ : Canon.Torus ≃ₜ Canon.Torus, ∀ i,
      (Canon.Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy (φ '' range (core i)) := by
  let i₀ : ι := Classical.arbitrary ι
  have hsimple : ∀ i, Canon.IsNontrivialSimpleClosedCurve (range (core i)) := fun i =>
    ⟨core i, ((core i).continuous.isClosedEmbedding (hci i)).isEmbedding, rfl, hn i⟩
  -- linear coordinates in which one curve is horizontal
  obtain ⟨p, q, ⟨β, α, hαβ⟩, k, -, hk⟩ :=
    Canon.exists_areAmbientIsotopic_torusCurve (hsimple i₀)
  set L := Canon.linearGluing q β α p (by linear_combination hαβ)
  set φ := k.trans L
  have hφ : φ '' range (core i₀) = range (Canon.torusCurve 0 1) := by
    rw [show ⇑φ = L ∘ k from rfl, image_comp, hk, Canon.linearGluing_image_range_torusCurve]
  have hsimple' : ∀ i, Canon.IsNontrivialSimpleClosedCurve (φ '' range (core i)) := fun i =>
    ⟨(φ : C(Canon.Torus, Canon.Torus)).comp (core i), φ.isEmbedding.comp
      ((core i).continuous.isClosedEmbedding (hci i)).isEmbedding, range_comp φ (core i),
      fun h => hn i (by
        convert h.comp_right (φ.symm : C(Canon.Torus, Canon.Torus)) using 1
        exact ContinuousMap.ext fun u => (φ.symm_apply_apply (core i u)).symm)⟩
  refine ⟨φ, fun i => ?_⟩
  have h0 : (Canon.Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (φ '' range (core i₀)) := by
    rw [hφ]
    exact ⟨Canon.isNontrivialSimpleClosedCurve_range_torusCurve isCoprime_one_right, rfl⟩
  rcases eq_or_ne i₀ i with rfl | h
  · exact h0
  · refine h0.of_disjoint (hsimple' i) ((disjoint_image_iff φ.injective).2 ?_)
    exact disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ => h (hcd _ _ z w (hz.trans hw.symm))

/-- The components of disjoint circles are the circles. -/
private theorem connectedComponentIn_range_copies {ι : Type} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {c : ι × Circle → Canon.Torus} (hc : Continuous c) (hi : Injective c)
    (i : ι) (z : Circle) : connectedComponentIn (range c) (c (i, z)) = range fun w => c (i, w) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Subset.antisymm (fun y hy => ?_) ((isPreconnected_range (by fun_prop :
    Continuous fun w => c (i, w))).subset_connectedComponentIn ⟨z, rfl⟩
      (range_subset_iff.2 fun w => ⟨(i, w), rfl⟩))
  let κ : ι × Circle ≃ₜ range c := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  obtain ⟨⟨i', w⟩, rfl⟩ := connectedComponentIn_subset _ _ hy
  rw [connectedComponentIn_eq_image (mem_range_self _)] at hy
  obtain ⟨b, hb, hby⟩ := hy
  have hb' : b = κ (i', w) := Subtype.ext hby
  have h1 := ((isPreconnected_connectedComponent.image (fun b => (κ.symm b).1)
    (by fun_prop : Continuous _).continuousOn).subsingleton (mem_image_of_mem _ hb)
      (mem_image_of_mem _ mem_connectedComponent))
  rw [hb', show (⟨c (i, z), mem_range_self _⟩ : range c) = κ (i, z) from rfl] at h1
  simp only [κ.symm_apply_apply] at h1
  exact ⟨w, by rw [h1]⟩

/-- **The annuli between bands round essential curves.**  The band `i` at the quarter `ε i` is
followed by an annulus up to the other quarter of the band `next i`; these annuli are disjoint
and are what the open bands of half-width `1 / 4` leave. -/
theorem exists_complementaryAnnuli {ι : Type} [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {j : ι × (Circle × ℝ) → Canon.Torus} (hj : IsOpenEmbedding j)
    (core : ι → C(Circle, Canon.Torus)) (hcore : ∀ i z, core i z = j (i, (z, 0)))
    (hn : ∀ i, ¬ (core i).Nullhomotopic) :
    ∃ (next : ι ≃ ι) (ε : ι → ℝ) (G : ι → C(Circle × I, Canon.Torus)),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, Injective (G i)) ∧
      (Pairwise fun i k => Disjoint (range (G i)) (range (G k))) ∧
      ⋃ i, range (G i) = (j '' {q | |q.2.2| < 1 / 4})ᶜ ∧
      (∀ i, circleAt (G i) 0 = range fun z => j (i, (z, ε i / 4))) ∧
      (∀ i, circleAt (G i) 1 = range fun z => j (next i, (z, -ε (next i) / 4))) ∧
      ((∀ i k : ι, i = k) ∨ ∀ i, next i ≠ i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hci : ∀ i, Injective (core i) := fun i z w h => by
    rw [hcore, hcore] at h
    exact congrArg (fun q : ι × (Circle × ℝ) => q.2.1) (hj.injective h)
  have hcd : ∀ i k z w, core i z = core k w → i = k := fun i k z w h => by
    rw [hcore, hcore] at h
    exact congrArg Prod.fst (hj.injective h)
  obtain ⟨φ, hrep⟩ := exists_horizontal core hci hcd hn
  -- all curves together
  let cores : ι × Circle → Canon.Torus := fun p => φ (core p.1 p.2)
  have hcc : Continuous cores :=
    φ.continuous.comp (continuous_prod_of_discrete_left.2 fun i => (core i).continuous)
  have hcinj : Injective cores := by
    intro a b h
    have h' : core a.1 a.2 = core b.1 b.2 := φ.injective h
    have hab : a.1 = b.1 := hcd _ _ _ _ h'
    rw [hab] at h'
    exact Prod.ext hab (hci _ h')
  set B := range cores
  let κ : ι × Circle ≃ₜ B := (hcc.isClosedEmbedding hcinj).isEmbedding.toHomeomorph
  let e : B × Ioo (-1 : ℝ) 1 → Canon.Torus := fun x =>
    φ (j ((κ.symm x.1).1, ((κ.symm x.1).2, (x.2 : ℝ))))
  have hassoc : IsOpenEmbedding fun x : B × Ioo (-1 : ℝ) 1 =>
      (((κ.symm x.1).1, ((κ.symm x.1).2, (x.2 : ℝ))) : ι × (Circle × ℝ)) :=
    (Homeomorph.prodAssoc ι Circle ℝ).isOpenEmbedding.comp
      (κ.symm.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have he : IsOpenEmbedding e := φ.isOpenEmbedding.comp (hj.comp hassoc)
  have he0 : ∀ b, e (b, ⟨0, by norm_num⟩) = b := fun b => by
    show φ (j ((κ.symm b).1, ((κ.symm b).2, 0))) = b
    rw [← hcore]
    exact congrArg Subtype.val (κ.apply_symm_apply b)
  have hslope : ∀ x ∈ B, (Canon.Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn B x) := by
    rintro _ ⟨⟨i, z⟩, rfl⟩
    rw [connectedComponentIn_range_copies hcc hcinj i z]
    convert hrep i
    exact range_comp φ (core i)
  obtain ⟨n, hn0, -, η, hηc, hη1, ψ, -, hψB, hψe⟩ := Canon.exists_torus_straightening
    (isCompact_range hcc) (range_nonempty _) he he0 hslope (β := fun _ => 0) continuous_const
    (fun u => by simp) (a := 1 / 4) (by norm_num) (by norm_num)
  -- the levels
  have hlevel : ∀ i, ∃ l : Fin n, ∀ z, (ψ (cores (i, z))).2 = height n l := fun i =>
    exists_level hn0 (by fun_prop) fun z => by
      obtain ⟨u, v, huv, m, hm⟩ := hψB.subset (mem_image_of_mem ψ (mem_range_self (i, z)))
      rw [sub_zero] at hm
      exact ⟨m, (congrArg Prod.snd huv).trans (by rw [hm]; rfl)⟩
  choose lev hlev using hlevel
  have hround : ∀ i, ∃ θ : Circle ≃ₜ Circle, ∀ z, ψ (cores (i, z)) = (θ z, height n (lev i)) :=
    fun i => by
    obtain ⟨θ, hθ⟩ := exists_homeomorph_of_injective (h := fun z => (ψ (cores (i, z))).1)
      (by fun_prop) fun z w h => congrArg Prod.snd
        (hcinj (ψ.injective (Prod.ext h ((hlev i z).trans (hlev i w).symm))))
    exact ⟨θ, fun z => Prod.ext (hθ z).symm (hlev i z)⟩
  choose θ hθ using hround
  have hlevinj : Injective lev := fun i k h => by
    obtain ⟨w, hw⟩ := (θ k).surjective (θ i 1)
    exact congrArg Prod.fst (hcinj (a₁ := (i, (1 : Circle))) (a₂ := (k, w))
      (ψ.injective (by rw [hθ, hθ, hw, h])))
  have hlevsurj : Surjective lev := fun l => by
    obtain ⟨-, ⟨⟨i, z⟩, rfl⟩, hx⟩ := hψB.superset
      (show ((1 : Circle), height n l) ∈ {w : Canon.Torus | ∃ u v : ℝ,
          w = (Circle.exp u, Circle.exp v) ∧ ∃ k : ℤ, v - (fun _ => (0 : ℝ)) u = k * (2 * π / n)}
        from ⟨0, ((l : ℕ) : ℝ) * (2 * π / n), by simp [height], (l : ℕ), by simp⟩)
    obtain ⟨m, hm⟩ := (height_eq_iff hn0).1 ((hlev i z).symm.trans (congrArg Prod.snd hx))
    exact ⟨i, fin_eq_of_eq_add_mul (m := m) (by exact_mod_cast hm)⟩
  let π₀ : ι ≃ Fin n := Equiv.ofBijective lev ⟨hlevinj, hlevsurj⟩
  have : NeZero n := ⟨hn0.ne'⟩
  let next : ι ≃ ι := π₀.trans ((Equiv.addRight 1).trans π₀.symm)
  have hnext : ∀ i, lev (next i) = lev i + 1 := fun i => π₀.apply_symm_apply _
  -- the collars of the curves in these coordinates
  let sgn : ι → ℝ := fun i => η (κ (i, 1))
  have hsgn : ∀ i z, η (κ (i, z)) = sgn i := fun i z => by
    have hf : IsLocallyConstant fun w : Circle => η (κ (i, w)) :=
      hηc.comp_continuous (by fun_prop)
    exact hf.apply_eq_of_preconnectedSpace z 1
  have hsgn1 : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => hη1 _
  have hsq : ∀ i, sgn i * sgn i = 1 := fun i => by rcases hsgn1 i with h | h <;> simp [h]
  let Ψ : Canon.Torus ≃ₜ Canon.Torus := φ.trans ψ
  have hband : ∀ i z t, |t| ≤ 1 / 4 →
      Ψ (j (i, (z, t))) = (θ i z, height n ((lev i : ℕ) + sgn i * t)) := fun i z t ht => by
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
    have h := hψe (κ (i, z)) ⟨t, ht'⟩ ht
    simp only [e, κ.symm_apply_apply] at h
    show ψ (φ (j (i, (z, t)))) = _
    rw [h, show ((κ (i, z) : B) : Canon.Torus) = cores (i, z) from rfl, hθ, hsgn]
    refine Prod.ext rfl ?_
    show height n (lev i : ℕ) * Circle.exp (sgn i * (2 * π / n) * t) = _
    rw [height, height, ← Circle.exp_add]
    congr 1
    ring
  have hband' : ∀ i z t, |t| ≤ 1 / 4 →
      Ψ (j (i, (z, t))) = (θ i z, height n ((π₀ i : ℕ) + sgn i * t)) := hband
  -- the annuli
  refine ⟨next, sgn, fun i => annulus Ψ (π₀ i), hsgn1, fun i p p' h => ?_, fun i k hik => ?_,
    iUnion_range_annulus hsgn1 hband', fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨-, h1, h2⟩ := annulus_eq hn0 Ψ h
    exact Prod.ext h1 h2
  · exact disjoint_left.2 fun y ⟨p, hp⟩ ⟨p', hp'⟩ =>
      hik (π₀.injective (annulus_eq hn0 Ψ (hp.trans hp'.symm)).1)
  · rw [show sgn i / 4 = sgn i * (1 / 4) by ring, range_side hsgn1 hband' i (by norm_num)]
    simp [circleAt, annulus]
  · rw [show -sgn (next i) / 4 = sgn (next i) * (-(1 / 4)) by ring,
      range_side hsgn1 hband' (next i) (by norm_num),
      show π₀ (next i) = π₀ i + 1 from hnext i, height_succ]
    refine congrArg range (funext fun u => ?_)
    show Ψ.symm (u, height n _) = _
    rw [Icc.coe_one]
    congr 3
    ring
  · rcases Nat.lt_or_ge n 2 with h | h
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact .inl fun i k => π₀.injective (Subsingleton.elim _ _)
    · refine .inr fun i hi => ?_
      have h1 := congrArg Fin.val ((hnext i).symm.trans (congrArg lev hi))
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at h1
      have h2 := (lev i).2
      rcases eq_or_ne ((lev i : ℕ) + 1) n with h' | h'
      · rw [h', Nat.mod_self] at h1
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega

end NormalSurfaces.AnnulusCut
