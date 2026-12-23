/-
Boundary tori of an irreducible 3-manifold with an incompressible torus are injective.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.SolidTorusRegion
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Bridge.Proofs.Manifold3.Irreducible

/-!
# The boundary tori are injective on fundamental groups

A boundary torus of an irreducible 3-manifold pushed into the interior either is injective, or
bounds a solid torus, which then carries the group of the whole manifold, or has all its loops
null in the manifold.  The second is not so when the manifold has a torus that is injective on
fundamental groups.  Nor is the third: the loop theorem would give a disc with essential rim on
such a torus, and the map to the circle across that disc is essential on it.

## Main results

* `NormalSurfaces.TorusUniqueness.not_injective_map_torus_solidTorus`
* `NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus`
* `NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

/-- A map of the torus to the solid torus is not injective on fundamental groups. -/
theorem not_injective_map_torus_solidTorus (f : C(Circle × Circle, Canon.SolidTorus))
    (p : Circle × Circle) : ¬ Injective (FundamentalGroup.map f p) := by
  intro h
  obtain ⟨z, w⟩ := p
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let φ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
    ((FundamentalGroup.circleProdEquiv (f (z, w)).1 (f (z, w)).2).toMonoidHom.comp
      (FundamentalGroup.map f (z, w))).comp (FundamentalGroup.torusEquiv z w).symm.toMonoidHom
  have hφ : Injective φ := ((FundamentalGroup.circleProdEquiv _ _).injective.comp h).comp
    (FundamentalGroup.torusEquiv z w).symm.injective
  let a : ℤ := Multiplicative.toAdd (φ (Multiplicative.ofAdd 1, 1))
  let b : ℤ := Multiplicative.toAdd (φ (1, Multiplicative.ofAdd 1))
  have hker : φ ((Multiplicative.ofAdd 1, 1) ^ b * (1, Multiplicative.ofAdd 1) ^ (-a)) = 1 := by
    rw [map_mul, map_zpow, map_zpow]
    apply Multiplicative.toAdd.injective
    simp [a, b]
    ring
  have hab := hφ (hker.trans (map_one φ).symm)
  simp only [Prod.pow_mk, one_zpow, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk_eq_one] at hab
  have hb : b = 0 := by simpa using congrArg Multiplicative.toAdd hab.1
  have hne : ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := fun h1 =>
    one_ne_zero (α := ℤ) (congrArg (fun q => Multiplicative.toAdd q.2) h1)
  exact hne (hφ ((Multiplicative.toAdd.injective
    (hb : Multiplicative.toAdd (φ _) = Multiplicative.toAdd 1)).trans (map_one φ).symm))

/-- A map stays injective on fundamental groups after a homeomorphism. -/
theorem injective_map_comp_homeomorph {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) (j : C(Y, Z)) {p : Y}
    (hj : Injective (FundamentalGroup.map j p)) :
    Injective (FundamentalGroup.map ((e : C(Z, W)).comp j) p) := by
  refine Canon.fundamentalGroup_map_injective_of_comp (g := (e.symm : C(W, Z))) ?_
  rwa [show (e.symm : C(W, Z)).comp ((e : C(Z, W)).comp j) = j from
    ContinuousMap.ext fun p => e.symm_apply_apply (j p)]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- If a level of a collar of one boundary component bounds a solid torus of the interior, the
manifold is the collar below that level with the solid torus. -/
theorem mem_collar_or_solidTorus (C : Canon.CollarPush 3 M)
    {B : Set (Canon.manifoldBoundary 3 M)} (hB : IsClopen B) (hBc : IsPreconnected B)
    (hBn : B.Nonempty) {f : Circle × ℂ → M} (hf : IsOpenEmbedding f)
    (hfi : range f ⊆ Canon.manifoldInterior 3 M)
    (hfb : f '' (univ ×ˢ sphere 0 1) = C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) = 1 / 4}) (y : M) :
    y ∈ C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) < 1 / 4} ∨ y ∈ f '' (univ ×ˢ closedBall 0 1) := by
  obtain ⟨hV, hVo, -, hcl, -⟩ := solidTorus_region hf
  rw [hfb] at hVo hcl
  set V := f '' (univ ×ˢ closedBall (0 : ℂ) 1)
  let lev : Set ℝ → Set M := fun R => C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ∈ R}
  have hlevc : ∀ {R : Set ℝ}, IsPreconnected R → R ⊆ Ico 0 1 → IsPreconnected (lev R) :=
    fun {R} hR hR' => by
      refine IsPreconnected.image ?_ _ C.isOpenEmbedding.continuous.continuousOn
      rw [show {p : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 | p.1 ∈ B ∧ (p.2 : ℝ) ∈ R} =
        B ×ˢ (Subtype.val ⁻¹' R) from rfl]
      refine hBc.prod (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hR']
  have hlevo : ∀ {R : Set ℝ} {U : Set ℝ}, IsOpen U → R ∩ Ico 0 1 = U ∩ Ico 0 1 →
      IsOpen (lev R) := fun {R U} hU hRU => by
    rw [show lev R = C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ∈ U} from congrArg (C.collar '' ·)
      (Set.ext fun p => and_congr_right fun _ => ⟨fun h => (hRU.subset ⟨h, p.2.2⟩).1,
        fun h => (hRU.superset ⟨h, p.2.2⟩).1⟩)]
    exact C.isOpenEmbedding.isOpenMap _ ((hB.isOpen.preimage continuous_fst).inter
      (hU.preimage (continuous_subtype_val.comp continuous_snd)))
  have hdis : ∀ {R : Set ℝ}, (1 / 4 : ℝ) ∉ R → Disjoint (lev R) (lev {1 / 4}) := fun {R} hR =>
    disjoint_left.2 fun z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩ => by
      rw [C.isOpenEmbedding.injective (hpz.trans hqz.symm)] at hp
      exact hR ((show (q.2 : ℝ) = 1 / 4 from hq.2) ▸ hp.2)
  change IsOpen (V \ lev {1 / 4}) at hVo
  change lev {1 / 4} ⊆ closure (V \ lev {1 / 4}) at hcl
  obtain ⟨b, hb⟩ := hBn
  -- the lower levels reach the boundary, so they are outside; the upper ones are inside
  have hlow : Disjoint (lev (Ico 0 (1 / 4))) V := by
    refine disjoint_iff_inter_eq_empty.2 <| not_nonempty_iff_eq_empty.1 fun h => b.2 ?_
    obtain ⟨z, -, hz⟩ := subset_of_isPreconnected_disjoint hV hVo
      (hlevc isPreconnected_Ico fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (hdis fun h => lt_irrefl _ h.2) h ⟨(b, ⟨0, by simp⟩), ⟨hb, by norm_num⟩, C.collar_zero b⟩
    rw [← hz]
    exact hfi (mem_range_self z)
  have hhigh : lev (Ioo (1 / 4) (1 / 2)) ⊆ V := by
    refine subset_of_isPreconnected_disjoint hV hVo
      (hlevc isPreconnected_Ioo fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hdis fun h => lt_irrefl _ h.1) ?_
    obtain ⟨v, ⟨p, hp, rfl⟩, hvV⟩ := mem_closure_iff.1
      (hcl ⟨(b, ⟨1 / 4, by norm_num, by norm_num⟩), ⟨hb, rfl⟩, rfl⟩) (lev (Ico 0 (1 / 2)))
      (hlevo (R := Ico 0 (1 / 2)) (U := Iio (1 / 2)) isOpen_Iio (Set.ext fun t =>
        ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩))
      ⟨(b, ⟨1 / 4, by norm_num, by norm_num⟩), ⟨hb, by norm_num⟩, rfl⟩
    rcases lt_trichotomy (p.2 : ℝ) (1 / 4) with h | h | h
    · exact absurd hvV.1 (disjoint_left.1 hlow ⟨p, ⟨hp.1, hp.2.1, h⟩, rfl⟩)
    · exact absurd ⟨p, ⟨hp.1, h⟩, rfl⟩ hvV.2
    · exact ⟨_, ⟨p, ⟨hp.1, h, hp.2.2⟩, rfl⟩, hvV.1⟩
  have hmidV : lev {1 / 4} ⊆ V := hcl.trans (closure_minimal sdiff_subset hV.isClosed)
  let Z : Set M := lev (Ico 0 (1 / 4)) ∪ V
  have hclosed : IsClosed Z := by
    rw [show Z = C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ≤ 1 / 4} ∪ V from ?_]
    · exact ((TorusFamily.isCompact_collarBelow C hB.isClosed (by norm_num)).union hV).isClosed
    refine subset_antisymm (union_subset_union_left _ (image_mono fun p hp =>
      ⟨hp.1, hp.2.2.le⟩)) (union_subset ?_ subset_union_right)
    rintro _ ⟨p, ⟨hp, hpt⟩, rfl⟩
    rcases hpt.lt_or_eq with h | h
    · exact .inl ⟨p, ⟨hp, p.2.2.1, h⟩, rfl⟩
    · exact .inr (hmidV ⟨p, ⟨hp, h⟩, rfl⟩)
  have hopen : IsOpen Z := by
    rw [show Z = lev (Ico 0 (1 / 2)) ∪ (V \ lev {1 / 4}) from ?_]
    · exact (hlevo (R := Ico 0 (1 / 2)) (U := Iio (1 / 2)) isOpen_Iio (Set.ext fun t =>
        ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩)).union hVo
    ext z
    constructor
    · rintro (⟨p, hp, rfl⟩ | h)
      · exact .inl ⟨p, ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩, rfl⟩
      · by_cases hz : z ∈ lev {1 / 4}
        · obtain ⟨p, hp, rfl⟩ := hz
          exact .inl ⟨p, ⟨hp.1, by rw [show (p.2 : ℝ) = 1 / 4 from hp.2]; norm_num⟩, rfl⟩
        · exact .inr ⟨h, hz⟩
    · rintro (⟨p, hp, rfl⟩ | h)
      · rcases lt_trichotomy (p.2 : ℝ) (1 / 4) with h | h | h
        · exact .inl ⟨p, ⟨hp.1, hp.2.1, h⟩, rfl⟩
        · exact .inr (hmidV ⟨p, ⟨hp.1, h⟩, rfl⟩)
        · exact .inr (hhigh ⟨p, ⟨hp.1, h, hp.2.2⟩, rfl⟩)
      · exact .inr h.1
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨_, .inl ⟨(b, ⟨0, by simp⟩), ⟨hb, by norm_num⟩, rfl⟩⟩
  exact (huniv.superset (mem_univ y)).imp
    (fun ⟨p, hp, e⟩ => ⟨p, ⟨hp.1, hp.2.2⟩, e⟩) id

/-- A boundary torus of an irreducible manifold is injective, or has all its loops null in the
manifold, or the manifold is a solid torus. -/
theorem injective_or_nullhomotopic_or_solidTorus_of_boundary_torus (hirr : Canon.IsIrreducible M)
    {B : Set (Canon.manifoldBoundary 3 M)} (hB : IsClopen B) (g : Canon.Torus ≃ₜ B) :
    (∀ x, Injective (FundamentalGroup.map
      (⟨fun p => ((g p).1 : M), by fun_prop⟩ : C(Canon.Torus, M)) x)) ∨
    (∀ γ : C(Circle, Canon.Torus),
      ((⟨fun p => ((g p).1 : M), by fun_prop⟩ : C(Canon.Torus, M)).comp γ).Nullhomotopic) ∨
    Nonempty (M ≃ₜ Canon.SolidTorus) := by
  let jB : C(Canon.Torus, M) := ⟨fun p => ((g p).1 : M), by fun_prop⟩
  refine or_iff_not_imp_left.2 fun hinj => ?_
  simp only [not_forall] at hinj
  obtain ⟨x₀, hx₀⟩ := hinj
  obtain ⟨C⟩ := (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
    (M := M)).nonempty_collarPush
  obtain ⟨ψ, hψ, hψv, hhom⟩ := TorusFamily.exists_pushIn C (s := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨D, eB, heB, hlow, -⟩ :=
    TorusFamily.exists_endCut C (ε := 1 / 4) (by norm_num) le_rfl hψ hψv hB
  obtain ⟨cs⟩ := TorusFamily.nonempty_chartedSpace_manifoldInterior (P := M)
  have := cs
  have hXirr := hirr.isIrreducible_manifoldInterior.toManifold3
  let e : Canon.Torus × ℝ → Canon.manifoldInterior 3 M := fun p =>
    D.collar (eB (g p.1), p.2)
  have he : IsOpenEmbedding e := D.isOpenEmbedding.comp
    (((g.trans eB).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have he0 : ∀ p, e (p, 0) = ψ (jB p) := fun p => (D.collar_zero _).trans (heB (g p))
  let ι : C(Canon.manifoldInterior 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let e₀ : C(Canon.Torus, Canon.manifoldInterior 3 M) := ψ.comp jB
  have hx₁ : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, Canon.manifoldInterior 3 M)) x₀) := by
    rw [show (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, Canon.manifoldInterior 3 M)) = e₀
      from ContinuousMap.ext he0]
    intro h
    exact hx₀ (Canon.fundamentalGroup_map_injective_of_comp (g := ψ) h)
  rcases CompressedTorus.exists_tube_or_ball hXirr he x₀ hx₁ with ⟨σ, hσ, hσb⟩ | ⟨b, hb, hbT⟩
  swap
  · -- the ball
    refine Or.inl fun γ => ?_
    obtain ⟨y, hy⟩ := (CompressedTorus.nullhomotopic_of_subset_ball hb
      ⟨fun z => e (γ z, 0), he.continuous.comp (by fun_prop)⟩
      (range_subset_iff.2 fun z => hbT (mem_range_self (γ z)))).comp_right ι
    refine ⟨y, (hhom.comp (.refl (jB.comp γ))).trans ?_⟩
    refine Eq.subst (motive := fun F : C(Circle, M) => F.Homotopic _) ?_ hy
    exact ContinuousMap.ext fun z => congrArg Subtype.val (he0 (γ z))
  -- the solid torus
  refine Or.inr ?_
  obtain ⟨F, hF, hσF⟩ := id hσ
  let ι' : Canon.manifoldInterior 3 M → M := Subtype.val
  have hFv : IsOpenEmbedding (ι' ∘ F) :=
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.comp hF
  have hfb : (ι' ∘ F) '' (univ ×ˢ sphere 0 1) =
      C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) = 1 / 4} := by
    have he1 : ∀ k, (e (k, 0) : M) = C.collar ((g k).1, ⟨1 / 4, by norm_num, by norm_num⟩) :=
      fun k => (congrArg Subtype.val (he0 k)).trans
        ((hψv _).trans (C.push_boundary (by norm_num) (by norm_num) _))
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨k, hk⟩ := hσb.subset
        ⟨(z, ⟨w, sphere_subset_closedBall hw⟩), ⟨(z, ⟨w, hw⟩), rfl⟩, rfl⟩
      exact ⟨((g k).1, ⟨1 / 4, by norm_num, by norm_num⟩), ⟨(g k).2, rfl⟩,
        (he1 k).symm.trans ((congrArg Subtype.val hk).trans (congrArg Subtype.val (hσF _)))⟩
    · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      obtain ⟨q, ⟨⟨z, w⟩, rfl⟩, hq⟩ := hσb.superset (mem_range_self (g.symm ⟨b, hb⟩))
      refine ⟨(z, w), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)⟩, ?_⟩
      rw [show t = ⟨1 / 4, by norm_num, by norm_num⟩ from Subtype.ext ht]
      refine ((congrArg Subtype.val ((hσF _).symm.trans hq)).trans (he1 _)).trans ?_
      rw [g.apply_symm_apply]
  have hconn : IsPreconnected B := by
    let : ConnectedSpace Circle := Circle.connectedSpace
    rw [show B = range fun p => (g p).1 from
      (Subtype.range_coe).symm.trans (g.surjective.range_comp Subtype.val).symm]
    exact isPreconnected_range (continuous_subtype_val.comp g.continuous)
  have hpush : ∀ x, ψ x ∈ range σ := fun x => by
    have hx : (ψ x : M) ∉ C.collar '' {p | (p.2 : ℝ) < 1 / 4} := by
      rw [hψv, ← mem_compl_iff, ← TorusFamily.range_push C (by norm_num) (by norm_num)]
      exact mem_range_self x
    obtain ⟨p, hp, he⟩ | ⟨z, hz, hq⟩ := mem_collar_or_solidTorus C hB hconn
      ⟨(g ((1 : Circle), (1 : Circle))).1, (g _).2⟩ hFv
      (range_subset_iff.2 fun z => (F z).2) hfb (ψ x)
    · exact absurd ⟨p, hp.2, he⟩ hx
    · exact ⟨(z.1, ⟨z.2, hz.2⟩), (hσF _).trans (Subtype.ext hq)⟩
  have hσe : IsEmbedding σ := by
    rw [show σ = F ∘ fun q : Canon.SolidTorus => (q.1, (q.2 : ℂ)) from funext hσF]
    exact hF.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hσψ : range σ ⊆ range ψ := by
    rintro _ ⟨q, rfl⟩
    by_contra hq
    have hlow : (σ q : M) ∈ C.collar '' {p | (p.2 : ℝ) < 1 / 4} := by
      by_contra h
      rw [← mem_compl_iff, ← TorusFamily.range_push C (by norm_num) (by norm_num)] at h
      obtain ⟨x, hx⟩ := h
      exact hq ⟨x, Subtype.ext ((hψv x).trans hx)⟩
    obtain ⟨p, hp, hpe⟩ := hlow
    obtain ⟨hV, hVo, -, -, -⟩ := solidTorus_region hFv
    rw [hfb] at hVo
    have hσV : ((σ q : Canon.manifoldInterior 3 M) : M) ∈
        (ι' ∘ F) '' (univ ×ˢ closedBall 0 1) :=
      ⟨(q.1, q.2), ⟨trivial, q.2.2⟩, congrArg Subtype.val (hσF q).symm⟩
    let seg : Set M := (fun t : Ico (0 : ℝ) (1 / 4) =>
      C.collar (p.1, ⟨t, t.2.1, t.2.2.trans (by norm_num)⟩)) '' univ
    have hseg : IsPreconnected seg := by
      have : PreconnectedSpace (Ico (0 : ℝ) (1 / 4)) :=
        Subtype.preconnectedSpace isPreconnected_Ico
      exact isPreconnected_univ.image _ (C.isOpenEmbedding.continuous.comp
        (by fun_prop)).continuousOn
    have hsub := subset_of_isPreconnected_disjoint hV hVo hseg (disjoint_left.2 ?_)
      ⟨_, ⟨⟨p.2, p.2.2.1, hp⟩, trivial, hpe⟩, hσV⟩
    · obtain ⟨z, -, hz⟩ := hsub ⟨⟨0, le_rfl, by norm_num⟩, trivial, rfl⟩
      exact p.1.2 ((hz.trans (C.collar_zero p.1)) ▸ (F z).2)
    · rintro _ ⟨t, -, rfl⟩ ⟨r, ⟨-, hr⟩, hrt⟩
      have := congrArg (fun a : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 => (a.2 : ℝ))
        (C.isOpenEmbedding.injective hrt)
      exact t.2.2.ne (this.symm.trans hr)
  have hσr : range ψ = range σ := subset_antisymm (range_subset_iff.2 hpush) hσψ
  have hψe : IsEmbedding ψ := hψ.isEmbedding
  exact ⟨hψe.toHomeomorph.trans ((Homeomorph.setCongr hσr).trans hσe.toHomeomorph.symm)⟩

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A thick disc meets the boundary over the rim of the disc. -/
theorem mem_boundary_thickDisc
    {c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1) :
    c q ∈ Canon.manifoldBoundary 3 M ↔ ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let β : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let c' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M := c ∘
      (Homeomorph.refl _).prodCongr β
  have hc' : IsOpenEmbedding c' :=
    hc.comp ((Homeomorph.refl _).prodCongr β).isOpenEmbedding
  have : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := ⟨(q.1, β.symm q.2)⟩
  have h1 := Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    (hc'.toOpenPartialHomeomorph _) (x := (q.1, β.symm q.2)) (by simp)
  rw [(Canon.isTopologicalManifoldWithBoundary_closedBall
    (n := 2)).mem_manifoldBoundary_prod_real_iff, Canon.mem_manifoldBoundary_closedBall_iff,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h1
  simpa [c'] using h1.symm

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The rim of a thick disc has a band on the boundary torus that carries it. -/
theorem exists_rim_band
    {c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) {B : Set (Canon.manifoldBoundary 3 M)} (hB : IsClopen B)
    (g : Canon.Torus ≃ₜ B) (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.Torus))
    (hδ : ∀ z, ((g (δ z)).1 : M) = c (⟨z, sphere_subset_closedBall z.2⟩, ⟨0, by simp⟩)) :
    ∃ (J : Circle × Ioo (-1 : ℝ) 1 → Canon.Torus)
      (toS : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (back : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)),
      IsOpenEmbedding J ∧ (∀ u, toS (back u) = u) ∧
      (∀ q, ((g (J q)).1 : M) = c (⟨toS q.1, sphere_subset_closedBall (toS q.1).2⟩, q.2)) ∧
      ∀ z, (δ.comp toS) z = J (z, ⟨0, by norm_num⟩) := by
  have hbd := mem_boundary_thickDisc hc
  let L : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  let L' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    ⟨L (z : ℂ), mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩
  have hL' : Continuous L' := (L.continuous.comp continuous_subtype_val).subtype_mk _
  let band : Circle × Ioo (-1 : ℝ) 1 → Canon.manifoldBoundary 3 M := fun q =>
    ⟨c (⟨L' q.1, sphere_subset_closedBall (L' q.1).2⟩, q.2),
      (hbd _).2 (mem_sphere_zero_iff_norm.1 (L' q.1).2)⟩
  have hbandc : Continuous band := (hc.continuous.comp (by fun_prop)).subtype_mk _
  have hbandB : ∀ q, band q ∈ B := by
    have : ConnectedSpace Circle := Circle.connectedSpace
    have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    refine fun q => (isPreconnected_range hbandc).subset_isClopen hB
      ⟨band (1, ⟨0, by simp⟩), mem_range_self _, ?_⟩ (mem_range_self q)
    convert (g (δ (L' 1))).2 using 1
    exact Subtype.ext (hδ (L' 1)).symm
  let J : Circle × Ioo (-1 : ℝ) 1 → Canon.Torus := fun q => g.symm ⟨band q, hbandB q⟩
  have hJv : ∀ q, ((g (J q)).1 : M) =
      c (⟨L' q.1, sphere_subset_closedBall (L' q.1).2⟩, q.2) := fun q => by
    simp [J, band]
  have hL'e : IsEmbedding L' := .of_comp hL' continuous_subtype_val
    (L.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  have hbande : IsEmbedding band := .of_comp hbandc continuous_subtype_val
    (hc.isEmbedding.comp ((((IsEmbedding.inclusion sphere_subset_closedBall).comp hL'e).prodMap
      IsEmbedding.id)))
  have hbando : IsOpen (range band) := by
    convert hc.isOpen_range.preimage
      (continuous_subtype_val (p := (· ∈ Canon.manifoldBoundary 3 M))) using 1
    ext y
    refine ⟨fun ⟨q, hq⟩ => hq ▸ ⟨_, rfl⟩, fun ⟨⟨w, t⟩, hw⟩ => ?_⟩
    have h1 : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 := (hbd (w, t)).1 (hw ▸ y.2)
    refine ⟨(⟨L.symm w, mem_sphere_zero_iff_norm.2 ((L.symm.norm_map _).trans h1)⟩, t),
      Subtype.ext ?_⟩
    show c (_, t) = (y : M)
    rw [← hw]
    exact congrArg (fun a => c (a, t)) (Subtype.ext (L.apply_symm_apply _))
  have hJo : IsOpenEmbedding J := by
    refine g.symm.isOpenEmbedding.comp (.of_comp _ hB.isOpen.isOpenEmbedding_subtypeVal ?_)
    exact ⟨hbande, hbando⟩
  let back : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun u => ⟨L.symm u, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
  exact ⟨J, ⟨L', hL'⟩, back, hJo, fun u => Subtype.ext (L.apply_symm_apply u),
    hJv,
    fun z => g.injective (Subtype.ext (Subtype.ext
      ((hδ _).trans (hJv (z, ⟨0, by norm_num⟩)).symm)))⟩

omit [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The map to the circle that winds once across a thick disc and is constant off it. -/
theorem exists_circleMap_across
    {c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) :
    ∃ f : C(M, Circle),
      (∀ q, f (c q) = Circle.exp (2 * Real.pi * max 0 (min 1 (2 * (q.2 : ℝ) + 1 / 2)))) ∧
      (∀ x, x ∉ c '' {q | |(q.2 : ℝ)| ≤ 1 / 4} → f x = 1) ∧
      ∀ t : ℝ, 1 / 4 ≤ |t| →
        Circle.exp (2 * Real.pi * max 0 (min 1 (2 * t + 1 / 2))) = 1 := by
  classical
  let tent : ℝ → ℝ := fun t => max 0 (min 1 (2 * t + 1 / 2))
  let f : M → Circle := Function.extend c (fun q => Circle.exp (2 * Real.pi * tent q.2)) 1
  have hfon : ∀ q, f (c q) = Circle.exp (2 * Real.pi * tent q.2) := fun q =>
    hc.injective.extend_apply _ _ q
  let K : Set M := c '' {q | |(q.2 : ℝ)| ≤ 1 / 4}
  have hK : IsClosed K := by
    have hcomp :
        {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 | |(q.2 : ℝ)| ≤ 1 / 4} =
        univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 4)) (1 / 4)) := by ext q; simp [abs_le]
    show IsClosed (c '' _)
    rw [hcomp]
    refine ((IsCompact.prod isCompact_univ ?_).image hc.continuous).isClosed
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_comm,
      inter_eq_left.2 (Icc_subset_Ioo (by norm_num) (by norm_num))]
    exact isCompact_Icc
  have htent : ∀ t : ℝ, 1 / 4 ≤ |t| → Circle.exp (2 * Real.pi * tent t) = 1 := by
    intro t ht
    rcases abs_choice t with e | e <;> rw [e] at ht
    · simp only [tent, min_eq_left (show (1 : ℝ) ≤ 2 * t + 1 / 2 by linarith),
        max_eq_right zero_le_one, mul_one, Circle.exp_two_pi]
    · simp only [tent, max_eq_left ((min_le_right 1 _).trans
        (show 2 * t + 1 / 2 ≤ 0 by linarith)), mul_zero, Circle.exp_zero]
  have hfoff : ∀ x, x ∉ K → f x = 1 := by
    intro x hx
    by_cases hxc : x ∈ range c
    · obtain ⟨q, rfl⟩ := hxc
      rw [hfon]
      exact htent _ (not_le.1 fun h => hx ⟨q, h, rfl⟩).le
    · exact Function.extend_apply' _ _ x hxc
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine hc.continuousAt_iff.1 ?_
      rw [show f ∘ c = fun q => Circle.exp (2 * Real.pi * tent q.2) from funext hfon]
      exact Continuous.continuousAt (by fun_prop)
    · exact (continuousAt_const (y := (1 : Circle))).congr
        (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))
          fun y hy => (hfoff y hy).symm)
  exact ⟨⟨f, hfc⟩, hfon, hfoff, htent⟩

omit [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A two-sided disc with essential rim on a boundary torus is crossed once by a loop of that
torus, which is then not null-homotopic in the manifold. -/
theorem exists_loop_not_nullhomotopic_of_disc {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (hφ : IsEmbedding φ)
    (h2 : Canon.IsTwoSided (range φ)) {B : Set (Canon.manifoldBoundary 3 M)} (hB : IsClopen B)
    (g : Canon.Torus ≃ₜ B) (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.Torus))
    (hδ : ∀ z, ((g (δ z)).1 : M) = φ ⟨z, sphere_subset_closedBall z.2⟩) (hn : ¬ δ.Nullhomotopic) :
    ∃ γ : C(Circle, Canon.Torus),
      ¬ ((⟨fun p => ((g p).1 : M), by fun_prop⟩ : C(Canon.Torus, M)).comp γ).Nullhomotopic := by
  obtain ⟨b, hb, hb0⟩ := h2
  let c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 → M := fun q =>
    b (hφ.toHomeomorph q.1, q.2)
  have hc : IsOpenEmbedding c :=
    hb.comp (hφ.toHomeomorph.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  have hc0 : ∀ w, c (w, ⟨0, by simp⟩) = φ w := fun w => hb0 _
  have hbd := mem_boundary_thickDisc hc
  obtain ⟨J, toS, back, hJo, htb, hJv, hδJ⟩ :=
    exists_rim_band hc hB g δ fun z => (hδ z).trans (hc0 _).symm
  have hδn : ¬ (δ.comp toS).Nullhomotopic := by
    intro h
    apply hn
    convert h.comp_left back using 1
    exact ContinuousMap.ext fun u => congrArg δ (htb u).symm
  obtain ⟨ψ, θ, hψ⟩ := Canon.exists_homeomorph_band hJo hδJ hδn (a := 1 / 4) (by norm_num)
    (by norm_num)
  -- the map to the circle across the disc
  let tent : ℝ → ℝ := fun t => max 0 (min 1 (2 * t + 1 / 2))
  obtain ⟨f, hfon, hfoff, htent⟩ := exists_circleMap_across hc
  refine ⟨⟨fun u => ψ.symm (1, u), by fun_prop⟩, fun hnull => ?_⟩
  obtain ⟨l, hl⟩ := Circle.exists_lift_of_nullhomotopic _
    (hnull.comp_right f)
  let V : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hval : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Circle.exp (l (V t)) = Circle.exp (2 * Real.pi * tent t) := by
    intro t ht
    rw [hl]
    show f ((g (ψ.symm (1, V t))).1 : M) = _
    rcases le_or_gt |t| (1 / 4) with h | h
    · let t' : Ioo (-1 : ℝ) 1 := ⟨t, by linarith [ht.1], by linarith [ht.2]⟩
      have hψt : J (θ 1, t') = ψ.symm (1, V t) :=
        ψ.injective ((hψ 1 t' h).trans (ψ.apply_symm_apply _).symm)
      rw [← hψt, hJv, hfon]
    · rw [htent t h.le]
      by_cases hK' : ((g (ψ.symm (1, V t))).1 : M) ∈ c '' {q | |(q.2 : ℝ)| ≤ 1 / 4}
      swap
      · exact hfoff _ hK'
      exfalso
      obtain ⟨⟨w, s⟩, hs, hws⟩ := hK'
      have h1 : ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 := (hbd (w, s)).1
          (hws ▸ (g (ψ.symm (1, V t))).1.2)
      let z : Circle := back ⟨w, mem_sphere_zero_iff_norm.2 h1⟩
      have hJz : J (z, s) = ψ.symm (1, V t) := g.injective (Subtype.ext (Subtype.ext (by
        rw [hJv, ← hws]
        exact congrArg (fun a => c (a, s))
          (Subtype.ext (congrArg Subtype.val (htb ⟨w, mem_sphere_zero_iff_norm.2 h1⟩) :)))))
      have hval' := hψ (θ.symm z) s hs
      rw [θ.apply_symm_apply, hJz, ψ.apply_symm_apply] at hval'
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hval' : V t = _)
      have hπ := Real.pi_pos
      have hm' : t = (s : ℝ) + m := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
        (by linear_combination hm)
      have hs' : |(s : ℝ)| ≤ 1 / 4 := hs
      have h0 : |(m : ℝ)| < 1 := by
        rw [abs_le] at hs'
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, hs'.1, hs'.2]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm'
      rw [hm', Int.cast_zero, add_zero] at h
      exact absurd hs' (not_le.2 h)
  have : PreconnectedSpace (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hdiff := Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t : Icc (-(1 / 2) : ℝ) (1 / 2) => l (V t))
    (g₂ := fun t : Icc (-(1 / 2) : ℝ) (1 / 2) =>
      2 * Real.pi * tent t + l (V (-(1 / 2))))
  have h0 : Circle.exp (l (V (-(1 / 2)))) = 1 := by
    rw [hval _ (by norm_num), htent _ (by norm_num)]
  have h := congrFun (hdiff (by fun_prop) (by fun_prop) (funext fun t => by
    simp only [comp_apply, Circle.exp_add, h0, mul_one]
    exact hval t t.2) ⟨-(1 / 2), by norm_num⟩ (by norm_num [tent])) ⟨1 / 2, by norm_num⟩
  simp only at h
  rw [show V (1 / 2) = V (-(1 / 2)) from Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩] at h
  norm_num [tent] at h

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- In an irreducible 3-manifold with only tori in its boundary these are injective on fundamental
groups, or the manifold is a solid torus. -/
theorem isPi1Injective_manifoldBoundary_or_solidTorus (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle)) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) ∨ Nonempty (M ≃ₜ Canon.SolidTorus) := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  obtain ⟨φ, hφ, h2, R, hR, hRn⟩ := Canon.exists_disc_of_not_isPi1Injective_boundary hnot
  have hMt := Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3) (M := M)
  have hbm : Canon.IsTopologicalManifoldWithBoundary 2 (Canon.manifoldBoundary 3 M) :=
    Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hMt.manifoldInterior_boundary_eq_univ
  have := hbm.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
  set x := R ⟨z₀, hz₀⟩
  let B : Set (Canon.manifoldBoundary 3 M) := connectedComponent x
  have hB : IsClopen B := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨k⟩ := hbd x x.2
  let g : Canon.Torus ≃ₜ B := k.symm.trans ((IsEmbedding.subtypeVal.homeomorphImage B).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)).symm
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  have hRB : ∀ z, R z ∈ B := fun z =>
    (isPreconnected_range R.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨z, rfl⟩
  let δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.Torus) :=
      ⟨fun z => g.symm ⟨R z, hRB z⟩, by fun_prop⟩
  have hgδ : ∀ z, (g (δ z)).1 = R z := fun z => by simp [δ]
  have hδn : ¬ δ.Nullhomotopic := fun h => hRn (by
    have h' := h.comp_right ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, _)).comp (g : C(_, _)))
    convert h' using 1
    exact ContinuousMap.ext fun z => (hgδ z).symm)
  obtain ⟨γ, hγ⟩ := exists_loop_not_nullhomotopic_of_disc hφ h2 hB g δ
    (fun z => by rw [hgδ, hR]) hδn
  rcases injective_or_nullhomotopic_or_solidTorus_of_boundary_torus hirr hB g with
    hi | hnull | h
  · refine absurd ?_ hδn
    let L : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
    let toS : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun z => ⟨L (z : ℂ),
      mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩, by fun_prop⟩
    let back : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
      ⟨fun u => ⟨L.symm u, mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have hnullM := (((contractible_iff_id_nullhomotopic _).1 inferInstance).comp_left
      ((⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩ :
        C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp toS)).comp_right
      (⟨φ, hφ.continuous⟩ : C(_, M))
    have h0 := Canon.nullhomotopic_of_injective
      (⟨fun p => ((g p).1 : M), by fun_prop⟩ : C(Canon.Torus, M)) (δ.comp toS) (hi _) (by
        convert hnullM using 1
        exact ContinuousMap.ext fun z => (congrArg Subtype.val (hgδ _)).trans (hR _))
    convert h0.comp_left back using 1
    exact ContinuousMap.ext fun u => congrArg δ (Subtype.ext (L.apply_symm_apply u).symm)
  · exact absurd (hnull γ) hγ
  · exact h

/-- **Boundary tori are injective**: in an irreducible 3-manifold with a torus that is injective
on fundamental groups and with only tori in its boundary. -/
theorem isPi1Injective_manifoldBoundary (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    (j : C(Circle × Circle, M)) (hj : ∀ p, Injective (FundamentalGroup.map j p)) :
    Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) := by
  refine (isPi1Injective_manifoldBoundary_or_solidTorus hirr hbd).resolve_right fun ⟨e⟩ => ?_
  exact not_injective_map_torus_solidTorus ((e : C(M, Canon.SolidTorus)).comp j) (1, 1)
    (injective_map_comp_homeomorph e j (hj _))

end NormalSurfaces.TorusUniqueness
