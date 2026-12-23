/-
Annuli between fibres in a fibred solid torus become vertical by an isotopy.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Annuli.Levels
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.SolidTorusRigidity

/-!
# Vertical annuli in a fibred solid torus

Disjoint bands in a fibred solid torus whose rims are fibres are vertical after an isotopy relative
to the complement of the open solid torus.

Route: the annuli are levels of some fibration of the solid torus with the old boundary fibres;
a fibre preserving extension makes it the pullback of the old one by a homeomorphism fixed on the
boundary, which is isotopic to the identity relative to the boundary.

## Main results

* `Manifold3.SeifertIsotopy.exists_verticalAnnuli`
-/

open Set Function Topology Metric
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.AnnulusCut (IsBand)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [CompactSpace M]

/-- **Vertical annuli.** Disjoint bands in a fibred solid torus with fibres as rims become vertical
by an isotopy relative to the outside of the open solid torus. -/
theorem exists_verticalAnnuli {S : SeifertFibration M} (V : S.FibredTube)
    (ι : Type) [Finite ι] (c : ι → (Circle × I) × ℝ → range V.toFun)
    (hband : ∀ k, IsBand (c k))
    (hdis : Pairwise fun k l => Disjoint (range fun a => c k (a, 0)) (range fun a => c l (a, 0)))
    (hrims : ∀ k (t : I), t = 0 ∨ t = 1 →
      (range fun z => (c k ((z, t), 0) : M)) ∈ S.fibres.classes) :
    ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel V.openPartᶜ g ∧
      ∀ k t, (range fun z => g (c k ((z, t), 0))) ∈ S.fibres.classes := by
  classical
  let κ : Canon.SolidTorus ≃ₜ range V.toFun :=
    (Homeomorph.prodComm _ _).trans V.isClosedEmbedding.isEmbedding.toHomeomorph
  obtain ⟨n, ⟨eι⟩⟩ : ∃ n, Nonempty (ι ≃ Fin n) := Finite.exists_equiv_fin ι
  let c' : Fin n → C((Circle × I) × ℝ, Canon.SolidTorus) := fun k =>
    ⟨fun x => κ.symm (c (eι.symm k) x),
      κ.symm.continuous.comp (hband _).isOpenEmbedding.continuous⟩
  have hκV : ∀ x, (κ x : M) = V.toFun (x.2, x.1) := fun _ => rfl
  have hrel : ∀ a b, S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus V.p V.α a b :=
    fun a b => Setoid.ext_iff.1 V.comap_fibres a b
  -- the fibres of the boundary as circles of coordinates
  obtain ⟨m, n', hmn⟩ := V.isCoprime
  have hC : (!![(V.α : ℤ), -V.p; m, n'] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![n', V.p; -m, (V.α : ℤ)] = 1 ∧
      (!![n', V.p; -m, (V.α : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![(V.α : ℤ), -V.p; m, n'] = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨_, _, hC.1, hC.2⟩
  let Φ : Canon.Torus ≃ₜ Canon.Torus :=
    (Homeomorph.prodComm Circle Circle).trans (Torus.monomialHomeo U)
  have hΦ1 : ∀ y : Canon.Torus, (Φ y).1 = orbitCoord V.p V.α (y.2, y.1) := fun y => by
    simp [Φ, U, Torus.monomialHomeo_apply, Torus.monomialMap_apply, orbitCoord]
  have hΦn : ¬ (⟨fun z => (Φ.symm (1, z)).1, by fun_prop⟩ : C(Circle, Circle)).Nullhomotopic := by
    have hval : ∀ z, (Φ.symm (1, z)).1 = z ^ (V.α : ℤ) := fun z => by
      have h : Φ (z ^ (V.α : ℤ), z ^ V.p) = (1, z) := by
        simp only [Φ, Homeomorph.trans_apply, Torus.monomialHomeo_apply,
          Torus.monomialMap_apply, U]
        refine Prod.ext ?_ ?_
        · show (z ^ V.p) ^ (V.α : ℤ) * (z ^ (V.α : ℤ)) ^ (-V.p) = 1
          rw [← zpow_mul, ← zpow_mul, ← zpow_add,
            show V.p * (V.α : ℤ) + (V.α : ℤ) * -V.p = 0 by ring, zpow_zero]
        · show (z ^ V.p) ^ m * (z ^ (V.α : ℤ)) ^ n' = z
          rw [← zpow_mul, ← zpow_mul, ← zpow_add,
            show V.p * m + (V.α : ℤ) * n' = 1 by linarith, zpow_one]
      rw [Φ.symm_apply_eq.2 h.symm]
    exact fun hn => Nat.cast_ne_zero.2 V.α_pos.ne'
      (Circle.eq_zero_of_nullhomotopic_zpow' hval hn)
  have hmodel : ∀ y y' : Canon.Torus,
      fibredSolidTorus V.p V.α ((Canon.SolidTorus.boundaryMap y).2, y.1)
        ((Canon.SolidTorus.boundaryMap y').2, y'.1) ↔ (Φ y).1 = (Φ y').1 := fun y y' => by
    have hd : ∀ y : Canon.Torus, Jordan.dir ((Canon.SolidTorus.boundaryMap y).2 : ℂ) = y.2 :=
      fun y => by
        have h := Jordan.dir_ofReal_mul one_pos y.2
        rwa [Complex.ofReal_one, one_mul] at h
    rw [fibredSolidTorus_iff_orbitCoord hmn (Circle.coe_ne_zero y.2), hd, hd, hΦ1, hΦ1]
    exact and_iff_right ((Circle.norm_coe _).trans (Circle.norm_coe _).symm)
  have hrim : ∀ i (e : I), e = 0 ∨ e = 1 → ∃ u, ∀ z, ∃ y : Canon.Torus,
      Canon.SolidTorus.boundaryMap y = c' i ((z, e), 0) ∧ (Φ y).1 = u := by
    intro i e he
    have hn : ∀ z, ‖((c' i ((z, e), 0)).2 : ℂ)‖ = 1 := fun z => by
      have hb : c (eι.symm i) ((z, e), 0) ∈ Canon.manifoldBoundary 3 (range V.toFun) :=
        ((hband _).mem_boundary ((z, e), 0)).2 he
      rw [← Canon.mem_manifoldBoundary_solidTorus_iff]
      exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff κ.symm.toOpenPartialHomeomorph
        (mem_univ _)).1 hb
    let y : Circle → Canon.Torus := fun z =>
      ((c' i ((z, e), 0)).1, ⟨(c' i ((z, e), 0)).2, mem_sphere_zero_iff_norm.2 (hn z)⟩)
    have hy : ∀ z, Canon.SolidTorus.boundaryMap (y z) = c' i ((z, e), 0) := fun z =>
      Prod.ext rfl (Subtype.ext rfl)
    refine ⟨(Φ (y 1)).1, fun z => ⟨y z, hy z, ((hmodel _ _).1 ?_).symm⟩⟩
    rw [← hrel]
    have hcl : ∀ z, V.toFun ((Canon.SolidTorus.boundaryMap (y z)).2, (y z).1) =
        c (eι.symm i) ((z, e), 0) := fun z => by
      rw [show (y z).1 = (Canon.SolidTorus.boundaryMap (y z)).1 from rfl, ← hκV, hy]
      exact congrArg Subtype.val (κ.apply_symm_apply _)
    rw [hcl, hcl]
    obtain ⟨x₀, hx₀⟩ := hrims (eι.symm i) e he
    exact S.fibres.trans (hx₀.le (mem_range_self 1)) (S.fibres.symm (hx₀.le (mem_range_self z)))
  obtain ⟨p, q, hpq, hq, G, hGb, hGl⟩ := exists_fibredLevels n c'
    (fun k => κ.symm.isOpenEmbedding.comp (hband _).isOpenEmbedding)
    (fun i j hij a b h => disjoint_left.1 (hdis (eι.symm.injective.ne hij)) ⟨a, rfl⟩
      ⟨b, (κ.symm.injective h).symm⟩) Φ hΦn hrim
  -- back to the model of the tube
  let K : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    G.symm.trans (Homeomorph.prodComm _ _)
  have hKb : ∀ z, ‖((K z).1 : ℂ)‖ = 1 ↔ ‖(z.1 : ℂ)‖ = 1 := fun z => by
    have h := norm_fst_eq_one_iff G (G.symm z)
    rw [G.apply_symm_apply] at h
    exact h.symm
  have hKrel : ∀ a b, ‖(a.1 : ℂ)‖ = 1 → ‖(b.1 : ℂ)‖ = 1 →
      (fibredSolidTorus p q a b ↔ fibredSolidTorus V.p V.α (K a) (K b)) := fun a b ha hb => by
    let pt : ∀ a, ‖((K a).1 : ℂ)‖ = 1 → Canon.Torus := fun a h =>
      ((K a).2, ⟨(K a).1, mem_sphere_zero_iff_norm.2 h⟩)
    have hpt : ∀ a h, Canon.SolidTorus.boundaryMap (pt a h) = G.symm a := fun a h =>
      Prod.ext rfl (Subtype.ext rfl)
    have h := hGb (pt a ((hKb a).2 ha)) (pt b ((hKb b).2 hb))
    rw [hpt _ ((hKb a).2 ha), hpt _ ((hKb b).2 hb), G.apply_symm_apply, G.apply_symm_apply] at h
    rw [h, ← hmodel, hpt _ ((hKb a).2 ha), hpt _ ((hKb b).2 hb)]
    rfl
  obtain ⟨A, hA, hArel⟩ := exists_fibrewise_eq_on_boundary V.isCoprime hpq
    (Int.natCast_ne_zero.2 V.α_pos.ne') hq K hKb hKrel
  let F : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    ((Homeomorph.prodComm _ _).trans G).trans A
  have hF : ∀ x, ‖(x.1 : ℂ)‖ = 1 → F x = x := fun x hx => by
    show A (G (x.2, x.1)) = x
    rw [hA _ ((norm_fst_eq_one_iff G _).2 hx)]
    show ((G.symm (G (x.2, x.1))).2, (G.symm (G (x.2, x.1))).1) = x
    rw [G.symm_apply_apply]
  obtain ⟨g, hg, hgV⟩ := exists_isIsotopicToIdRel_openPart_compl V F hF
  refine ⟨g, hg, fun k t => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, eι.symm i = k := ⟨eι k, eι.symm_apply_apply k⟩
  -- the circle of the annulus goes onto a class
  let l : Circle → closedBall (0 : ℂ) 1 × Circle := fun z => F ((c' i ((z, t), 0)).2,
    (c' i ((z, t), 0)).1)
  have hlV : ∀ z, g (c (eι.symm i) ((z, t), 0)) = V.toFun (l z) := fun z => by
    rw [← hgV, ← hκV]
    exact congrArg (fun x : range V.toFun => g x) (κ.apply_symm_apply _).symm
  have hlrel : ∀ z, fibredSolidTorus V.p V.α (l 1) (l z) := fun z =>
    (hArel _ _).1 (hGl i 1 z t)
  refine ⟨V.toFun (l 1), Set.ext fun y => ?_⟩
  show (∃ z, g (c (eι.symm i) ((z, t), 0)) = y) ↔ S.fibres y (V.toFun (l 1))
  constructor
  · rintro ⟨z, rfl⟩
    rw [hlV]
    exact S.fibres.symm ((hrel _ _).2 (hlrel z))
  · intro h
    obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ _ (S.fibres.symm h) (mem_range_self _)
    obtain ⟨z, hz⟩ := exists_eq_of_fibred ⟨m, n', hmn⟩ (l := l) (by fun_prop) (fun z z' e => by
      have e' := hlV z
      rw [e, ← hlV] at e'
      exact congrArg (fun w => w.1.1)
        ((hband _).isOpenEmbedding.injective (Subtype.ext (g.injective e')))) hlrel
          ((hrel _ _).1 (S.fibres.symm h))
    exact ⟨z, by rw [hlV, hz]⟩

end Manifold3.SeifertIsotopy

end
