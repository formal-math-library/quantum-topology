import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# Capping a surface cut along several circles at once

A closed oriented surface cut along the cores of finitely many disjoint bands and capped by two
discs at each of them, by cutting and capping along one core after the other. Off the cores the
surface is the new one without the centres of the discs, the sides of the bands are the punctured
discs, and the Euler characteristic has grown by two for each band.

## Main definitions

* `Canon.coreCompl e`: the complement of the cores of the bands;
* `Canon.BandCapping S e`: the data of the capped surface.

## Main results

* `Canon.nonempty_bandCapping`: disjoint bands can be cut and capped;
* `Canon.BandCapping.isLocalDiffeomorphAt_toFun`: the map is a local diffeomorphism off the cores;
* `Canon.BandCapping.connectedSpace`: the capped surface is connected if the complement is.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The sign of a side of a band. -/
def coreSide (b : Bool) : ℝ := bif b then 1 else -1

lemma coreSide_mul_self (b : Bool) : coreSide b * coreSide b = 1 := by cases b <;> simp [coreSide]

lemma coreSide_ne_zero (b : Bool) : coreSide b ≠ 0 := by cases b <;> simp [coreSide]

/-- The complement of the cores of the bands. -/
def coreCompl {ι X : Type*} (e : ι → ℝ × ℝ → X) : Set X :=
  {y | ∀ i t, e i (t, 0) ≠ y}

/-- A point of a band off its axis is off all cores. -/
lemma apply_mem_coreCompl {ι M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (i : ι) {q : ℝ × ℝ} (hq : q.2 ≠ 0) : e i q ∈ coreCompl e := fun j t h => by
  obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hd hji) ⟨_, h⟩ ⟨q, rfl⟩
  exact hq ((he j).injective_mod _ _ h).1.symm

/-- The complement of finitely many cores is open. -/
lemma isOpen_coreCompl {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {e : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) : IsOpen (coreCompl e) := by
  have h : coreCompl e = (⋃ i, ((he i).parallel 0).range)ᶜ := by
    ext y
    simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    exact ⟨fun h i ⟨t, ht⟩ => h i t ht, fun h i t ht => h i ⟨t, ht⟩⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun i =>
    ((he i).parallel 0).isCompact_range.isClosed).isOpen_compl

/-- A band followed by a diffeomorphism of an open set containing it is a band. -/
theorem IsAnnularBand.comp_leftInvOn {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    {f : M → N} {g : N → M} {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V)
    (hbU : range b ⊆ U) (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U)
    (hg : ContMDiffOn (𝓡 2) (𝓡 2) ∞ g V) (hfV : MapsTo f U V) (hgf : LeftInvOn g f U) :
    IsAnnularBand (𝓡 2) fun q => f (b q) := by
  have hfb : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => f (b q)) q := fun q =>
    (hf.contMDiffAt (hU.mem_nhds (hbU ⟨q, rfl⟩))).comp q hb.contMDiff.contMDiffAt
  refine ⟨hfb, fun x s => congrArg f (hb.periodic x s), fun p q h => hb.injective_mod p q ?_,
    fun q => ?_⟩
  · rw [← hgf (hbU ⟨p, rfl⟩), ← hgf (hbU ⟨q, rfl⟩)]
    exact congrArg g h
  · have hga : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (f (b q)) :=
      hg.contMDiffAt (hV.mem_nhds (hfV (hbU ⟨q, rfl⟩)))
    have hcomp := mfderiv_comp q (hga.mdifferentiableAt (by simp))
      ((hfb q).mdifferentiableAt (by simp))
    rw [show (g ∘ fun q => f (b q)) = b from funext fun q => hgf (hbU ⟨q, rfl⟩)] at hcomp
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f (b q)) q) :=
      Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) g (f (b q))) (by
        rw [← ContinuousLinearMap.coe_comp, ← hcomp]
        exact (hb.bijective_mfderiv q).1)
    let L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f (b q)) q).toLinearMap
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simp)).1 hinj⟩

/-- A closed oriented surface made by cutting along the cores of bands and capping. -/
structure BandCapping (S : ClosedOrientedManifold 2) {n : ℕ} (e : Fin n → ℝ × ℝ → S.carrier) where
  /-- The capped surface. -/
  surface : ClosedOrientedManifold 2
  /-- The map to the capped surface. -/
  toFun : S.carrier → surface.carrier
  /-- The map back. -/
  invFun : surface.carrier → S.carrier
  /-- The discs, one at each side of each band. -/
  disc : Fin n × Bool → EuclideanSpace ℝ (Fin 2) → surface.carrier
  isLocalDiffeomorph_disc : ∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (disc k)
  injective_disc : ∀ k, Injective (disc k)
  disjoint_disc : Pairwise (Disjoint on fun k => range (disc k))
  contMDiffOn_toFun : ContMDiffOn (𝓡 2) (𝓡 2) ∞ toFun (coreCompl e)
  contMDiffOn_invFun : ContMDiffOn (𝓡 2) (𝓡 2) ∞ invFun (range fun k => disc k 0)ᶜ
  mapsTo_toFun : MapsTo toFun (coreCompl e) (range fun k => disc k 0)ᶜ
  mapsTo_invFun : MapsTo invFun (range fun k => disc k 0)ᶜ (coreCompl e)
  leftInvOn : LeftInvOn invFun toFun (coreCompl e)
  rightInvOn : RightInvOn invFun toFun (range fun k => disc k 0)ᶜ
  preservesOrientationAt : ∀ x ∈ coreCompl e,
    PreservesOrientationAt S.orientation surface.orientation toFun x
  toFun_band : ∀ i b (q : ℝ × ℝ), 0 < coreSide b * q.2 →
    toFun (e i q) = disc (i, b) (turnPolar (q.1, coreSide b * q.2))
  hasEulerChar : ∀ χ, HasEulerChar S.carrier χ → HasEulerChar surface.carrier (χ + 2 * n)

/-- Disjoint bands on a closed oriented surface can be cut and capped. -/
theorem nonempty_bandCapping : ∀ {n : ℕ} {S : ClosedOrientedManifold 2}
    (e : Fin n → ℝ × ℝ → S.carrier), (∀ i, IsAnnularBand (𝓡 2) (e i)) →
    Pairwise (Disjoint on fun i => range (e i)) → Nonempty (BandCapping S e) := by
  intro n
  induction n with
  | zero =>
    intro S e _ _
    refine ⟨{
      surface := S
      toFun := id
      invFun := id
      disc := fun k => k.1.elim0
      isLocalDiffeomorph_disc := fun k => k.1.elim0
      injective_disc := fun k => k.1.elim0
      disjoint_disc := fun k => k.1.elim0
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn
      mapsTo_toFun := fun _ _ ⟨k, _⟩ => k.1.elim0
      mapsTo_invFun := fun _ _ i => i.elim0
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      preservesOrientationAt := fun x _ => preservesOrientationAt_id x
      toFun_band := fun i => i.elim0
      hasEulerChar := fun χ hχ => by simpa using hχ }⟩
  | succ n ih =>
    intro S e he hd
    set l := Fin.last n
    have he0 := he l
    set γ := he0.parallel 0
    obtain ⟨c, hc⟩ := γ.exists_cutAndCap_band he0 fun t => rfl
    have hγo : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
    have hco : IsOpen ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) :=
      (toFinite _).isClosed.isOpen_compl
    have hoff : ∀ i : Fin n, range (e i.castSucc) ⊆ γ.rangeᶜ := fun i => by
      rintro _ ⟨q, rfl⟩ ⟨t, ht⟩
      exact disjoint_left.1 (hd (Fin.castSucc_lt_last i).ne) ⟨q, rfl⟩ ⟨_, ht⟩
    let e' : Fin n → ℝ × ℝ → c.surface.carrier := fun i q => c.toFun (e i.castSucc q)
    have he' : ∀ i, IsAnnularBand (𝓡 2) (e' i) := fun i =>
      (he i.castSucc).comp_leftInvOn hγo hco (hoff i) c.contMDiffOn_toFun c.contMDiffOn_invFun
        c.mapsTo_toFun c.leftInvOn
    have hd' : Pairwise (Disjoint on fun i => range (e' i)) := fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have h : e j.castSucc q = e i.castSucc p := by
        rw [← c.leftInvOn (hoff i ⟨p, rfl⟩), ← c.leftInvOn (hoff j ⟨q, rfl⟩)]
        exact congrArg c.invFun hq
      exact disjoint_left.1 (hd (Fin.castSucc_injective n |>.ne hij)) ⟨p, rfl⟩ ⟨q, h⟩
    obtain ⟨C⟩ := ih e' he' hd'
    -- the side of the last band
    let d₀ : Bool → EuclideanSpace ℝ (Fin 2) → c.surface.carrier :=
      fun b => bif b then c.disc₁ else c.disc₂
    have hd₀ : ∀ b v, v ≠ 0 → ∃ q : ℝ × ℝ, q.2 ≠ 0 ∧ c.toFun (e l q) = d₀ b v := fun b v hv => by
      have hn := norm_pos_iff.2 hv
      set a := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi)
      cases b
      · refine ⟨(a, -‖v‖), neg_ne_zero.2 hn.ne', ?_⟩
        rw [← hc, c.toFun_band_neg _ (neg_neg_of_pos hn), neg_neg, turnPolar_arg]
        rfl
      · refine ⟨(a, ‖v‖), hn.ne', ?_⟩
        rw [← hc, c.toFun_band_pos _ hn, turnPolar_arg]
        rfl
    have hd₀core : ∀ b v, d₀ b v ∈ coreCompl e' := fun b v i t h => by
      rcases eq_or_ne v 0 with rfl | hv
      · refine c.mapsTo_toFun (hoff i ⟨(t, 0), rfl⟩) ?_
        cases b
        · exact Or.inr h
        · exact Or.inl h
      · obtain ⟨q, hq, hqe⟩ := hd₀ b v hv
        have hql : e l q ∈ γ.rangeᶜ := fun ⟨s, hs⟩ => hq ((he0.injective_mod _ _ hs).1.symm)
        have h' : e i.castSucc (t, 0) = e l q := by
          rw [← c.leftInvOn (hoff i ⟨(t, 0), rfl⟩), ← c.leftInvOn hql]
          exact congrArg c.invFun (h.trans hqe.symm)
        exact disjoint_left.1 (hd (Fin.castSucc_lt_last i).ne) ⟨_, rfl⟩ ⟨q, h'.symm⟩
    let dd : Fin (n + 1) × Bool → EuclideanSpace ℝ (Fin 2) → C.surface.carrier := fun k =>
      Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin 2) → C.surface.carrier)
        (fun v => C.toFun (d₀ k.2 v)) (fun i => C.disc (i, k.2)) k.1
    have hddl : ∀ b, dd (l, b) = fun v => C.toFun (d₀ b v) := fun b => by simp [dd, l]
    have hddc : ∀ i b, dd (Fin.castSucc i, b) = C.disc (i, b) := fun i b => by simp [dd]
    -- a point of a disc of the rest comes from a band of the rest
    have hrest : ∀ i b v, v ≠ 0 → ∃ q : ℝ × ℝ, q.2 ≠ 0 ∧ C.toFun (e' i q) = C.disc (i, b) v := by
      intro i b v hv
      have hn := norm_pos_iff.2 hv
      refine ⟨((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi),
        coreSide b * ‖v‖), mul_ne_zero (coreSide_ne_zero b) hn.ne', ?_⟩
      rw [C.toFun_band i b _ (by rw [← mul_assoc, coreSide_mul_self, one_mul]; exact hn),
        ← mul_assoc, coreSide_mul_self, one_mul, turnPolar_arg]
    have hR : ∀ k, IsOpen (coreCompl e') ∧ (∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (dd k) v) ∧
        Injective (dd k) := by
      rintro ⟨i, b⟩
      refine ⟨isOpen_coreCompl he', ?_⟩
      cases i using Fin.lastCases with
      | cast i => rw [hddc]; exact ⟨C.isLocalDiffeomorph_disc _, C.injective_disc _⟩
      | last =>
        rw [hddl]
        have hd₀l : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d₀ b) := by
          cases b
          exacts [c.isLocalDiffeomorph_disc₂, c.isLocalDiffeomorph_disc₁]
        have hd₀i : Injective (d₀ b) := by
          cases b
          exacts [c.injective_disc₂, c.injective_disc₁]
        refine ⟨fun v => ?_, fun v w h => hd₀i ?_⟩
        · have : Nonempty c.surface.carrier := ⟨c.disc₁ 0⟩
          have hC : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ C.toFun (d₀ b v) :=
            isLocalDiffeomorphAt_of_injOn (isOpen_coreCompl he') C.contMDiffOn_toFun
              C.leftInvOn.injOn (fun y hy => ?_) (hd₀core b v)
          · exact (hd₀l v).comp (g := C.toFun) (hg := hC)
          · have hga : ContMDiffAt (𝓡 2) (𝓡 2) ∞ C.invFun (C.toFun y) :=
              C.contMDiffOn_invFun.contMDiffAt ((finite_range _).isClosed.isOpen_compl.mem_nhds
                (C.mapsTo_toFun hy))
            have hfa : ContMDiffAt (𝓡 2) (𝓡 2) ∞ C.toFun y :=
              C.contMDiffOn_toFun.contMDiffAt ((isOpen_coreCompl he').mem_nhds hy)
            have hcomp := mfderiv_comp y (hga.mdifferentiableAt (by simp))
              (hfa.mdifferentiableAt (by simp))
            have hev : C.invFun ∘ C.toFun =ᶠ[𝓝 y] id :=
              eventually_of_mem ((isOpen_coreCompl he').mem_nhds hy) fun z hz => C.leftInvOn hz
            rw [hev.mfderiv_eq, mfderiv_id] at hcomp
            have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) C.toFun y) :=
              Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) C.invFun (C.toFun y)) (by
                rw [← ContinuousLinearMap.coe_comp, ← hcomp]
                exact fun _ _ h => h)
            let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
              (mfderiv (𝓡 2) (𝓡 2) C.toFun y).toLinearMap
            exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).1 hinj⟩
        · exact C.leftInvOn.injOn (hd₀core b v) (hd₀core b w) h
    have hcentre : (range fun k => dd k 0) =
        insert (C.toFun (d₀ true 0)) (insert (C.toFun (d₀ false 0))
          (range fun k => C.disc k 0)) := by
      ext y
      constructor
      · rintro ⟨⟨i, b⟩, rfl⟩
        cases i using Fin.lastCases with
        | cast i => simp [hddc]
        | last =>
          change dd (l, b) 0 ∈ _
          cases b <;> simp [hddl]
      · rintro (rfl | rfl | ⟨⟨i, b⟩, rfl⟩)
        exacts [⟨(l, true), by simp [hddl]⟩, ⟨(l, false), by simp [hddl]⟩,
          ⟨(i.castSucc, b), by simp [hddc]⟩]
    have hmem : ∀ x ∈ coreCompl e, x ∈ γ.rangeᶜ ∧ c.toFun x ∈ coreCompl e' := fun x hx => by
      have hxγ : x ∈ γ.rangeᶜ := fun ⟨t, ht⟩ => hx l t ht
      refine ⟨hxγ, fun i t h => hx i.castSucc t ?_⟩
      rw [← c.leftInvOn (hoff i ⟨(t, 0), rfl⟩), ← c.leftInvOn hxγ]
      exact congrArg c.invFun h
    have hinv : ∀ y ∈ (range fun k => dd k 0)ᶜ, y ∈ (range fun k => C.disc k 0)ᶜ ∧
        C.invFun y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) := fun y hy => by
      rw [hcentre] at hy
      simp only [mem_compl_iff, mem_insert_iff, not_or] at hy
      refine ⟨hy.2.2, ?_⟩
      rintro (h | h)
      · exact hy.1 ((C.rightInvOn hy.2.2).symm.trans (congrArg C.toFun h))
      · exact hy.2.1 ((C.rightInvOn hy.2.2).symm.trans (congrArg C.toFun h))
    refine ⟨{
      surface := C.surface
      toFun := C.toFun ∘ c.toFun
      invFun := c.invFun ∘ C.invFun
      disc := dd
      isLocalDiffeomorph_disc := fun k v => (hR k).2.1 v
      injective_disc := fun k => (hR k).2.2
      disjoint_disc := ?_
      contMDiffOn_toFun := C.contMDiffOn_toFun.comp
        (c.contMDiffOn_toFun.mono fun x hx => (hmem x hx).1) fun x hx => (hmem x hx).2
      contMDiffOn_invFun := c.contMDiffOn_invFun.comp
        (C.contMDiffOn_invFun.mono fun y hy => (hinv y hy).1) fun y hy => (hinv y hy).2
      mapsTo_toFun := fun x hx h => ?_
      mapsTo_invFun := fun y hy i t h => ?_
      leftInvOn := fun x hx => by
        simp only [comp_apply]
        rw [C.leftInvOn (hmem x hx).2, c.leftInvOn (hmem x hx).1]
      rightInvOn := fun y hy => by
        simp only [comp_apply]
        rw [c.rightInvOn (hinv y hy).2, C.rightInvOn (hinv y hy).1]
      preservesOrientationAt := fun x hx =>
        (C.preservesOrientationAt _ (hmem x hx).2).comp (c.preservesOrientationAt x (hmem x hx).1)
          ((C.contMDiffOn_toFun.contMDiffAt
            ((isOpen_coreCompl he').mem_nhds (hmem x hx).2)).mdifferentiableAt (by simp))
          ((c.contMDiffOn_toFun.contMDiffAt
            (hγo.mem_nhds (hmem x hx).1)).mdifferentiableAt (by simp))
      toFun_band := fun i b q hq => ?_
      hasEulerChar := fun χ hχ => ?_ }⟩
    · -- the discs are disjoint
      rintro ⟨i, b⟩ ⟨j, b'⟩ hne
      have key : ∀ i b b', Disjoint (range (dd (Fin.castSucc i, b))) (range (dd (l, b'))) := by
        intro i b b'
        rw [hddc, hddl]
        refine disjoint_left.2 ?_
        rintro _ ⟨v, rfl⟩ ⟨w, hw : C.toFun (d₀ b' w) = C.disc (i, b) v⟩
        rcases eq_or_ne v 0 with rfl | hv
        · exact C.mapsTo_toFun (hd₀core b' w) ⟨(i, b), hw.symm⟩
        · obtain ⟨q, hq, hqe⟩ := hrest i b v hv
          have hqc : e' i q ∈ coreCompl e' := apply_mem_coreCompl he' hd' i hq
          have h1 : d₀ b' w = e' i q := C.leftInvOn.injOn (hd₀core b' w) hqc (hw.trans hqe.symm)
          rcases eq_or_ne w 0 with rfl | hw0
          · refine c.mapsTo_toFun (hoff i ⟨q, rfl⟩) ?_
            cases b'
            · exact Or.inr h1.symm
            · exact Or.inl h1.symm
          · obtain ⟨p, hp, hpe⟩ := hd₀ b' w hw0
            have h2 : e l p = e i.castSucc q :=
              c.leftInvOn.injOn (fun ⟨s, hs⟩ => hp ((he0.injective_mod _ _ hs).1.symm))
                (hoff i ⟨q, rfl⟩) (hpe.trans h1)
            exact disjoint_left.1 (hd (Fin.castSucc_lt_last i).ne) ⟨q, rfl⟩ ⟨p, h2⟩
      cases i using Fin.lastCases with
      | cast i =>
        cases j using Fin.lastCases with
        | cast j =>
          change Disjoint (range (dd _)) (range (dd _))
          rw [hddc, hddc]
          exact C.disjoint_disc fun h => hne (by simpa using h)
        | last => exact key i b b'
      | last =>
        cases j using Fin.lastCases with
        | cast j => exact (key j b' b).symm
        | last =>
          change Disjoint (range (dd (l, b))) (range (dd (l, b')))
          rw [hddl, hddl]
          refine disjoint_left.2 ?_
          rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
          have h := C.leftInvOn.injOn (hd₀core b' w) (hd₀core b v) hw
          have hbb : b ≠ b' := fun h' => hne (by rw [h'])
          cases b <;> cases b' <;> simp at hbb
          · exact disjoint_left.1 c.disjoint_discs ⟨w, h⟩ ⟨v, rfl⟩
          · exact disjoint_left.1 c.disjoint_discs ⟨v, rfl⟩ ⟨w, h⟩
    · rw [hcentre] at h
      simp only [comp_apply, mem_insert_iff] at h
      rcases h with h | h | h
      · refine c.mapsTo_toFun (hmem x hx).1 (Or.inl ?_)
        exact C.leftInvOn.injOn (hmem x hx).2 (hd₀core true 0) h
      · refine c.mapsTo_toFun (hmem x hx).1 (Or.inr ?_)
        exact C.leftInvOn.injOn (hmem x hx).2 (hd₀core false 0) h
      · exact C.mapsTo_toFun (hmem x hx).2 h
    · cases i using Fin.lastCases with
      | cast i =>
        refine C.mapsTo_invFun (hinv y hy).1 i t ?_
        change c.toFun (e i.castSucc (t, 0)) = C.invFun y
        rw [h, comp_apply, c.rightInvOn (hinv y hy).2]
      | last => exact c.mapsTo_invFun (hinv y hy).2 ⟨t, h⟩
    · cases i using Fin.lastCases with
      | cast i => rw [hddc]; exact C.toFun_band i b q hq
      | last =>
        rw [hddl, comp_apply]
        congr 1
        cases b
        · rw [← hc, c.toFun_band_neg q (by simpa [coreSide] using hq)]
          simp [d₀, coreSide]
        · rw [← hc, c.toFun_band_pos q (by simpa [coreSide] using hq)]
          simp [d₀, coreSide]
    · have h := C.hasEulerChar _ (ClosedOrientedManifold.hasEulerChar_add_two_of_cut γ
        (disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩)
        c.contMDiffOn_toFun.continuousOn c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun
        c.mapsTo_invFun c.leftInvOn c.rightInvOn hχ)
      convert h using 1
      push_cast
      ring

/-- A surface cut along bands and capped is locally diffeomorphic to it off the cores. -/
theorem BandCapping.isLocalDiffeomorphAt_toFun {S : ClosedOrientedManifold 2} {n : ℕ}
    {e : Fin n → ℝ × ℝ → S.carrier} (C : BandCapping S e) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    {x : S.carrier} (hx : x ∈ coreCompl e) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ C.toFun x :=
  have : Nonempty C.surface.carrier := ⟨C.toFun x⟩
  have : Nonempty S.carrier := ⟨x⟩
  isLocalDiffeomorphAt_of_injOn (isOpen_coreCompl he) C.contMDiffOn_toFun C.leftInvOn.injOn
    (fun y hy => (PreservesOrientation.bijective
      (A := (differential (𝓡 2) (𝓡 2) C.toFun y).toLinearMap) (C.preservesOrientationAt y hy) :)) hx

/-- The capped surface is connected if the complement of the cores is. -/
theorem BandCapping.connectedSpace {S : ClosedOrientedManifold 2} {n : ℕ}
    {e : Fin n → ℝ × ℝ → S.carrier} (C : BandCapping S e) (hc : IsConnected (coreCompl e)) :
    ConnectedSpace C.surface.carrier := by
  have himg : C.toFun '' coreCompl e = (range fun k => C.disc k 0)ᶜ :=
    Subset.antisymm (image_subset_iff.2 fun x hx => C.mapsTo_toFun hx)
      fun y hy => ⟨C.invFun y, C.mapsTo_invFun hy, C.rightInvOn hy⟩
  have hconn : IsConnected (range fun k => C.disc k 0)ᶜ :=
    himg ▸ hc.image _ C.contMDiffOn_toFun.continuousOn
  have hdense : Dense (range fun k => C.disc k 0)ᶜ := by
    classical
    simpa using dense_compl_finset_surface (Finset.univ.image fun k => C.disc k 0)
  exact connectedSpace_iff_univ.2 (hdense.closure_eq ▸ hconn.closure)

end Canon

end
