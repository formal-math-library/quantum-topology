import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscsDeformation
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscLocalInverse

/-!
# Discs inside the discs of a framed embedding

Composition with a framed embedding of discs is a bijection from the families of framed embeddings
of discs into those discs to the families landing in its range.

## Main definitions

* `Canon.FramedEmbeddingFamily.compose`

## Main results

* `Canon.FramedEmbeddingFamily.compose_injective`, `Canon.FramedEmbeddingFamily.exists_compose_eq`
-/

open CategoryTheory Set Metric Canon.Bordism
open scoped unitInterval Topology

namespace Canon.FramedEmbeddingFamily

variable {n k c l l' : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : FramedSubmanifold n E}

/-- The derivative of a disc on a column of a matrix, in the framing of the manifold. -/
theorem fibreDeriv_sum_single (j : FramedEmbeddingFamily M k l) (i : Fin k) (x : Disc n)
    (s : TopologicalSimplex l) (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    fibreDeriv (discExtend fun x s ↦ (j.toFun i x s : E)) (x.1, s)
        (∑ b, A b a • EuclideanSpace.single b 1) =
      ∑ b, (j.homotopy (((i, x), s), 1) * A) b a • M.vec (j.toFun i x s) b := by
  simp only [map_sum, map_smul, j.homotopy_one, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  exact congrArg (· • _) (Finset.sum_congr rfl fun v _ ↦ mul_comm _ _)

variable (j : FramedEmbeddingFamily M c 0)

/-- The point over which a constant family is taken. -/
abbrev base : TopologicalSimplex 0 := stdSimplex.vertex 0

section Compose

variable (d : BallDiscs.Family n (SegalGamma.mk k) (SegalGamma.mk c) l)
  (hd : ∀ i, d.map.toFun i ≠ none)

/-- The target of a disc. -/
def composeTarget (i : Fin k) : Fin c :=
  (d.map.toFun i).get (Option.isSome_iff_ne_none.2 (hd i))

theorem map_eq_composeTarget (i : Fin k) : d.map.toFun i = some (composeTarget d hd i) :=
  (Option.some_get _).symm

/-- The point of the target disc to which a point of a disc is sent. -/
noncomputable def innerPoint (i : Fin k) (x : Disc n) (s : TopologicalSimplex l) : Disc n :=
  (d.disc i (hd i)).toFun (0 : Fin 1) x s

theorem continuous_innerPoint (i : Fin k) :
    Continuous fun q : Disc n × TopologicalSimplex l ↦ innerPoint d hd i q.1 q.2 :=
  (d.disc i (hd i)).continuous_toFun (0 : Fin 1)

/-- The homotopy of framings of discs inside the discs of `j`. -/
noncomputable def composeHomotopy :
    C(((Fin k × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) where
  toFun q := j.homotopy (((composeTarget d hd q.1.1.1, innerPoint d hd q.1.1.1 q.1.1.2 q.1.2),
      base), q.2) * (d.disc q.1.1.1 (hd q.1.1.1)).homotopy ((((0 : Fin 1), q.1.1.2), q.1.2), q.2)
  continuous_toFun := by
    have hc : ∀ i, Continuous fun q : (Disc n × TopologicalSimplex l) × I ↦
        j.homotopy (((composeTarget d hd i, innerPoint d hd i q.1.1 q.1.2), base), q.2) *
          (d.disc i (hd i)).homotopy ((((0 : Fin 1), q.1.1), q.1.2), q.2) := fun i ↦ by
      refine (j.homotopy.continuous.comp ?_).matrix_mul
        ((d.disc i (hd i)).homotopy.continuous.comp (by fun_prop))
      exact ((continuous_const.prodMk ((continuous_innerPoint d hd i).comp continuous_fst)).prodMk
        continuous_const).prodMk continuous_snd
    exact ((continuous_prod_of_discrete_left (f := fun p : Fin k ×
      ((Disc n × TopologicalSimplex l) × I) ↦
        j.homotopy (((composeTarget d hd p.1, innerPoint d hd p.1 p.2.1.1 p.2.1.2), base), p.2.2) *
          (d.disc p.1 (hd p.1)).homotopy ((((0 : Fin 1), p.2.1.1), p.2.1.2), p.2.2))).2 hc).comp
      (by fun_prop : Continuous fun q : ((Fin k × Disc n) × TopologicalSimplex l) × I ↦
        (q.1.1.1, ((q.1.1.2, q.1.2), q.2)))

theorem smooth_compose (i : Fin k) : IsSmoothAlongFibres
    (discExtend fun x s ↦ (j.toFun (composeTarget d hd i) (innerPoint d hd i x s) base : E))
      (ball 0 1 ×ˢ univ) := by
  have hu := ((j.smooth (composeTarget d hd i)).pullback
    (g := fun _ : TopologicalSimplex l ↦ base) continuous_const).mono
      (V := ball 0 1 ×ˢ univ) fun q hq ↦ ⟨hq.1, mem_univ _⟩
  refine (hu.comp ((d.disc i (hd i)).smooth (0 : Fin 1)) (isOpen_ball.prod isOpen_univ)
    (isOpen_ball.prod isOpen_univ) fun q hq ↦ ⟨?_, mem_univ _⟩).congr
      (isOpen_ball.prod isOpen_univ) fun q hq ↦ ?_
  · simp only [discExtend, dif_pos hq.1]
    exact (innerPoint d hd i ⟨q.1, hq.1⟩ q.2).2
  · refine (dif_pos hq.1).trans ?_
    exact (discExtend_coe (fun x s ↦ (j.toFun (composeTarget d hd i) x s : E))
      (innerPoint d hd i ⟨q.1, hq.1⟩ q.2) base).symm.trans
        (congrArg (fun e ↦ discExtend (fun x s ↦ (j.toFun (composeTarget d hd i) x s : E))
          (e, base)) (discExtend_coe (fun x s ↦ ((d.disc i (hd i)).toFun (0 : Fin 1) x s :
            EuclideanSpace ℝ (Fin n))) ⟨q.1, hq.1⟩ q.2).symm)

/-- Discs inside the discs of `j`, as discs in the manifold. -/
noncomputable def compose : FramedEmbeddingFamily M k l where
  toFun i x s := j.toFun (composeTarget d hd i) (innerPoint d hd i x s) base
  homotopy := composeHomotopy j d hd
  smooth := smooth_compose j d hd
  injective s a b h := by
    have h' := j.injective base (a₁ := (composeTarget d hd a.1, innerPoint d hd a.1 a.2 s))
      (a₂ := (composeTarget d hd b.1, innerPoint d hd b.1 b.2 s)) h
    simp only [Prod.mk.injEq] at h'
    by_cases hab : a.1 = b.1
    · obtain ⟨i, x⟩ := a
      obtain ⟨i', y⟩ := b
      obtain rfl : i = i' := hab
      obtain rfl : x = y := (Prod.ext_iff.1 ((d.disc i (hd i)).injective s
        (a₁ := ((0 : Fin 1), x)) (a₂ := ((0 : Fin 1), y)) h'.2)).2
      rfl
    · exact absurd h'.2 (d.disjoint a.1 b.1 (hd a.1) (hd b.1) hab
        (by rw [map_eq_composeTarget d hd, map_eq_composeTarget d hd, h'.1]) a.2 b.2 s)
  det_ne_zero q := by
    simp only [composeHomotopy, ContinuousMap.coe_mk, Matrix.det_mul]
    exact mul_ne_zero (j.det_ne_zero _) ((d.disc _ _).det_ne_zero _)
  homotopy_zero p := by
    simp [composeHomotopy, FramedEmbeddingFamily.homotopy_zero]
  homotopy_one i x s a := by
    let u := fun e : EuclideanSpace ℝ (Fin n) ↦
      discExtend (fun x s ↦ (j.toFun (composeTarget d hd i) x s : E)) (e, base)
    let y := fun e : EuclideanSpace ℝ (Fin n) ↦
      discExtend (fun x s ↦ ((d.disc i (hd i)).toFun (0 : Fin 1) x s :
        EuclideanSpace ℝ (Fin n))) (e, s)
    have hy : y x.1 = (innerPoint d hd i x s).1 := discExtend_coe _ x s
    have h₁ : HasFDerivAt u (fibreDeriv (discExtend fun x s ↦
        (j.toFun (composeTarget d hd i) x s : E)) ((innerPoint d hd i x s).1, base)) (y x.1) := by
      rw [hy]
      exact (j.smooth _).hasFDerivAt (q := ((innerPoint d hd i x s).1, base))
        ⟨(innerPoint d hd i x s).2, mem_univ _⟩
    have h₂ := ((d.disc i (hd i)).smooth (0 : Fin 1)).hasFDerivAt
      (q := (x.1, s)) ⟨x.2, mem_univ _⟩
    have hev : (fun e ↦ discExtend (fun x s ↦
        (j.toFun (composeTarget d hd i) (innerPoint d hd i x s) base : E)) (e, s)) =ᶠ[𝓝 x.1]
          fun e ↦ u (y e) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ by
        simp only [u, y, discExtend, dif_pos he]
        exact (discExtend_coe (fun x s ↦ (j.toFun (composeTarget d hd i) x s : E))
          (innerPoint d hd i ⟨e, he⟩ s) base).symm
    rw [Bordism.fibreDeriv, ((HasFDerivAt.comp (g := u) (f := y) x.1 h₁ h₂).congr_of_eventuallyEq
      hev).fderiv, ContinuousLinearMap.comp_apply, (d.disc i (hd i)).homotopy_one (0 : Fin 1) x s a]
    exact fibreDeriv_sum_single j _ _ _ _ a

theorem compose_comap (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    compose j (d.comap u) hd = (compose j d hd).comap u :=
  rfl

end Compose

/-- Composition with `j` is injective. -/
theorem compose_injective {d d' : BallDiscs.Family n (SegalGamma.mk k) (SegalGamma.mk c) l}
    (hd : ∀ i, d.map.toFun i ≠ none) (hd' : ∀ i, d'.map.toFun i ≠ none)
    (h : compose j d hd = compose j d' hd') : d = d' := by
  have key : ∀ i x s, composeTarget d hd i = composeTarget d' hd' i ∧
      innerPoint d hd i x s = innerPoint d' hd' i x s := fun i x s ↦ by
    have h' := j.injective base (a₁ := (composeTarget d hd i, innerPoint d hd i x s))
      (a₂ := (composeTarget d' hd' i, innerPoint d' hd' i x s))
      (congrFun (congrFun (congrFun (congrArg FramedEmbeddingFamily.toFun h) i) x) s)
    simpa only [Prod.mk.injEq] using h'
  refine DiscsInOpens.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) fun i h₁ h₂ ↦ ?_
  · rw [map_eq_composeTarget d hd i, map_eq_composeTarget d' hd' i,
      (key i ⟨0, mem_ball_self one_pos⟩ (stdSimplex.vertex 0)).1]
  refine FramedEmbeddingFamily.ext (funext fun v ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun ⟨⟨⟨v, x⟩, s⟩, t⟩ ↦ ?_) <;> obtain rfl : v = 0 := Subsingleton.elim _ _
  · exact (key i x s).2
  · have hh : j.homotopy (((composeTarget d hd i, innerPoint d hd i x s), base), t) *
          (d.disc i h₁).homotopy ((((0 : Fin 1), x), s), t) =
        j.homotopy (((composeTarget d' hd' i, innerPoint d' hd' i x s), base), t) *
          (d'.disc i h₂).homotopy ((((0 : Fin 1), x), s), t) :=
      DFunLike.congr_fun (congrArg FramedEmbeddingFamily.homotopy h) (((i, x), s), t)
    rw [(key i x s).1, (key i x s).2] at hh
    exact ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (j.det_ne_zero _))).mul_left_cancel hh

/-- Every family landing in the range of `j` is a composite with `j`. -/
theorem exists_compose_eq (g : FramedEmbeddingFamily M k l)
    (hg : ∀ i x s, g.toFun i x s ∈ range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) :
    ∃ d hd, compose j d hd = g := by
  choose p hp using hg
  have huniq : ∀ i x s t (y : Disc n), j.toFun t y base = g.toFun i x s → p i x s = (t, y) :=
    fun i x s t y h ↦ j.injective base (a₂ := (t, y)) ((hp i x s).trans h.symm)
  have hloc : ∀ i (q₀ : Disc n × TopologicalSimplex l), ∃ (W : Set E) (ψ : E → _), IsOpen W ∧
      (g.toFun i q₀.1 q₀.2 : E) ∈ W ∧
      IsSmoothAlongFibres (fun q : E × PUnit.{1} ↦ ψ q.1) (W ×ˢ univ) ∧
      ∀ x s, (g.toFun i x s : E) ∈ W →
        (p i x s).1 = (p i q₀.1 q₀.2).1 ∧ ((p i x s).2 : EuclideanSpace ℝ (Fin n)) =
          ψ (g.toFun i x s) := fun i q₀ ↦ by
    obtain ⟨W, ψ, hW, hp₀, hψ, hinv⟩ :=
      exists_localInverse j (p i q₀.1 q₀.2).1 (p i q₀.1 q₀.2).2 base
    refine ⟨W, ψ, hW, ?_, hψ, fun x s hxs ↦ ?_⟩
    · rwa [← show (j.toFun (p i q₀.1 q₀.2).1 (p i q₀.1 q₀.2).2 base) = g.toFun i q₀.1 q₀.2 from
        hp i q₀.1 q₀.2]
    · obtain ⟨hy, hy'⟩ := hinv _ hxs
      rw [huniq i x s _ _ hy']
      exact ⟨rfl, rfl⟩
  have hgc : ∀ i, Continuous fun q : Disc n × TopologicalSimplex l ↦
      (g.toFun i q.1 q.2 : E) := fun i ↦ continuous_subtype_val.comp (g.continuous_toFun i)
  let t : Fin k → Fin c := fun i ↦ (p i ⟨0, mem_ball_self one_pos⟩ (stdSimplex.vertex 0)).1
  have hconst : ∀ i x s, (p i x s).1 = t i := fun i x s ↦ by
    have : PreconnectedSpace (Disc n) :=
      Subtype.preconnectedSpace (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      (f := fun q : Disc n × TopologicalSimplex l ↦ (p i q.1 q.2).1) ?_ (x, s) (_, _)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ ↦ ?_
    obtain ⟨W, ψ, hW, h₀, -, h⟩ := hloc i q₀
    exact ((hgc i).continuousAt.eventually (hW.mem_nhds h₀)).mono fun q hq ↦ (h q.1 q.2 hq).1
  have hsmooth : ∀ i, IsSmoothAlongFibres
      (discExtend fun x s ↦ ((p i x s).2 : EuclideanSpace ℝ (Fin n))) (ball 0 1 ×ˢ univ) :=
    fun i ↦ IsSmoothAlongFibres.of_local fun q hq ↦ by
      obtain ⟨W, ψ, hW, h₀, hψ, h⟩ := hloc i (⟨q.1, hq.1⟩, q.2)
      let G := discExtend fun x s ↦ (g.toFun i x s : E)
      have hU : IsOpen (ball 0 1 ×ˢ univ ∩ G ⁻¹' W) :=
        (g.smooth i).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) hW
      refine ⟨_, hU, ⟨hq, ?_⟩, ?_⟩
      · show G q ∈ W
        rwa [show G q = (g.toFun i ⟨q.1, hq.1⟩ q.2 : E) from dif_pos hq.1]
      refine (((hψ.pullback (g := fun _ : TopologicalSimplex l ↦ PUnit.unit)
        continuous_const).mono (V := W ×ˢ univ) fun a ha ↦ ⟨ha.1, mem_univ _⟩).comp
          ((g.smooth i).mono inter_subset_left) hU (hW.prod isOpen_univ)
          fun a ha ↦ ⟨ha.2, mem_univ _⟩).congr hU fun a ha ↦ ?_
      have ha' : G a = (g.toFun i ⟨a.1, ha.1.1⟩ a.2 : E) := dif_pos ha.1.1
      refine (dif_pos ha.1.1).trans ((h ⟨a.1, ha.1.1⟩ a.2 ?_).2.trans (congrArg ψ ha'.symm))
      rw [← ha']
      exact ha.2
  have hpc : ∀ i, Continuous fun q : Disc n × TopologicalSimplex l ↦ (p i q.1 q.2).2 := fun i ↦
    Continuous.subtype_mk (((hsmooth i).continuousOn.comp_continuous
      (f := fun q : Disc n × TopologicalSimplex l ↦ (q.1.1, q.2)) (by fun_prop)
      fun q ↦ ⟨q.1.2, mem_univ _⟩).congr fun q ↦ discExtend_coe _ _ _) _
  let J : Fin k → ((Fin 1 × Disc n) × TopologicalSimplex l) × I → Matrix (Fin n) (Fin n) ℝ :=
    fun i q ↦ j.homotopy (((t i, (p i q.1.1.2 q.1.2).2), base), q.2)
  have hJ : ∀ i, Continuous (J i) := fun i ↦ j.homotopy.continuous.comp
    (((continuous_const.prodMk ((hpc i).comp (f := fun q : ((Fin 1 × Disc n) ×
      TopologicalSimplex l) × I ↦ (q.1.1.2, q.1.2)) (by fun_prop))).prodMk
        continuous_const).prodMk continuous_snd)
  let K : ∀ i, C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) :=
    fun i ↦ ⟨fun q ↦ (J i q)⁻¹ * g.homotopy (((i, q.1.1.2), q.1.2), q.2), by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (((hJ i).matrix_det.inv₀ fun q ↦ j.det_ne_zero _).smul (hJ i).matrix_adjugate
        ).matrix_mul (g.homotopy.continuous.comp (by fun_prop))⟩
  let d : BallDiscs.Family n (SegalGamma.mk k) (SegalGamma.mk c) l :=
    { map := ⟨fun i ↦ some (t i)⟩
      disc := fun i _ ↦
        { toFun := fun _ x s ↦ (p i x s).2
          homotopy := K i
          smooth := fun _ ↦ hsmooth i
          injective := fun s a b hab ↦ by
            refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ?_
            refine (Prod.ext_iff.1 (g.injective s (a₁ := (i, a.2)) (a₂ := (i, b.2)) ?_)).2
            show g.toFun i a.2 s = g.toFun i b.2 s
            rw [← hp i a.2 s, ← hp i b.2 s]
            show j.toFun (p i a.2 s).1 _ base = j.toFun (p i b.2 s).1 _ base
            rw [hconst, hconst]
            exact congrArg (fun y ↦ j.toFun (t i) y base) hab
          det_ne_zero := fun q ↦ by
            simp only [K, ContinuousMap.coe_mk, Matrix.det_mul, Matrix.det_nonsing_inv,
              Ring.inverse_eq_inv']
            exact mul_ne_zero (inv_ne_zero (j.det_ne_zero _)) (g.det_ne_zero _)
          homotopy_zero := fun q ↦ by
            simp [K, J, FramedEmbeddingFamily.homotopy_zero]
          homotopy_one := fun v x s a ↦ by
            obtain rfl : v = 0 := Subsingleton.elim _ _
            refine injective_fibreDeriv j (t i) (p i x s).2 base (Eq.trans ?_
              (fibreDeriv_sum_single j (t i) (p i x s).2 base
                (K i ((((0 : Fin 1), x), s), 1)) a).symm)
            have hy := (hsmooth i).hasFDerivAt (q := (x.1, s)) ⟨x.2, mem_univ _⟩
            have hu : HasFDerivAt
                (fun e ↦ discExtend (fun x s ↦ (j.toFun (t i) x s : E)) (e, base))
                (fibreDeriv (discExtend fun x s ↦ (j.toFun (t i) x s : E)) ((p i x s).2.1, base))
                (discExtend (fun x s ↦ ((p i x s).2 : EuclideanSpace ℝ (Fin n))) (x.1, s)) := by
              rw [discExtend_coe]
              exact (j.smooth _).hasFDerivAt (q := ((p i x s).2.1, base))
                ⟨(p i x s).2.2, mem_univ _⟩
            have hev : (fun e ↦ discExtend (fun x s ↦ (g.toFun i x s : E)) (e, s)) =ᶠ[𝓝 x.1]
                fun e ↦ discExtend (fun x s ↦ (j.toFun (t i) x s : E))
                  (discExtend (fun x s ↦ ((p i x s).2 : EuclideanSpace ℝ (Fin n))) (e, s), base) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ by
                have h₁ : discExtend (fun x s ↦ ((p i x s).2 : EuclideanSpace ℝ (Fin n))) (e, s) =
                    (p i ⟨e, he⟩ s).2 := dif_pos he
                beta_reduce
                rw [h₁, discExtend_coe, show discExtend (fun x s ↦ (g.toFun i x s : E)) (e, s) =
                  (g.toFun i ⟨e, he⟩ s : E) from dif_pos he, ← hp i ⟨e, he⟩ s, ← hconst i ⟨e, he⟩ s]
            have hchain := ((HasFDerivAt.comp
              (g := fun e ↦ discExtend (fun x s ↦ (j.toFun (t i) x s : E)) (e, base))
              (f := fun e ↦ discExtend (fun x s ↦ ((p i x s).2 : EuclideanSpace ℝ (Fin n))) (e, s))
              x.1 hu hy).congr_of_eventuallyEq hev).fderiv
            refine (DFunLike.congr_fun hchain (EuclideanSpace.single a 1)).symm.trans ?_
            refine (g.homotopy_one i x s a).trans ?_
            rw [show K i ((((0 : Fin 1), x), s), 1) = (J i ((((0 : Fin 1), x), s), 1))⁻¹ *
              g.homotopy (((i, x), s), 1) from rfl]
            simp only [J]
            rw [Matrix.mul_nonsing_inv_cancel_left _ _ (Ne.isUnit (j.det_ne_zero _))]
            rw [show j.toFun (t i) (p i x s).2 base = g.toFun i x s by
              rw [← hp i x s, ← hconst i x s]] }
      inside := fun _ _ _ _ _ _ ↦ trivial
      disjoint := fun i i' _ _ hne he x y s heq ↦ hne (congrArg Prod.fst
        (g.injective s (a₁ := (i, x)) (a₂ := (i', y)) (by
          have ht : t i = t i' := Option.some_injective _ he
          have heq' : (p i x s).2 = (p i' y s).2 := heq
          show g.toFun i x s = g.toFun i' y s
          rw [← hp i x s, ← hp i' y s]
          show j.toFun (p i x s).1 _ base = j.toFun (p i' y s).1 _ base
          rw [hconst, hconst, ht, heq']))) }
  refine ⟨d, fun i ↦ Option.some_ne_none _,
    FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
      (ContinuousMap.ext fun ⟨⟨⟨i, x⟩, s⟩, τ⟩ ↦ ?_)⟩
  · show j.toFun (t i) (p i x s).2 base = _
    rw [← hp i x s, ← hconst i x s]
  · show J i ((((0 : Fin 1), x), s), τ) *
      ((J i ((((0 : Fin 1), x), s), τ))⁻¹ * g.homotopy (((i, x), s), τ)) = _
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (Ne.isUnit (j.det_ne_zero _))

end Canon.FramedEmbeddingFamily
