import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.TubeLongitude
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryCharacter

/-!
# The group of a knot in a surgery from a diagram

Let all components but one of a link in general position be surgered along tubes. The group of
the surgery off the component left is the Wirtinger group of a diagram of the whole link with the
longitudes of the framings of the tubes killed.

## Main results

* `Canon.LinkDiagram.Visits.exists_isSurgeredGroup`
* `Canon.IsPairPresentation.exists_isSurgeredGroup`
-/

noncomputable section

open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- A loop that is the image of a loop in a disc has the trivial class. -/
theorem fromPath_map_eq_one_of_closedBall {X : Type*} [TopologicalSpace X] {R : ℝ} (hR : 0 ≤ R)
    (D : C(↥(closedBall (0 : ℂ) R), X)) {z : ↥(closedBall (0 : ℂ) R)} (q : Path z z) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map D.continuous)) = 1 := by
  have : ContractibleSpace ↥(closedBall (0 : ℂ) R) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 hR)
  have h := (SimplyConnectedSpace.paths_homotopic q (Path.refl z)).map D
  rw [show (Path.refl z).map D.continuous = Path.refl (D z) from Path.ext rfl] at h
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L L' : Link}

/-- Surgery on all components but one of a link with a diagram without free circles leaves, off
that component, the surgered group of the diagram for the framings of the tubes. -/
theorem exists_isSurgeredGroup (V : D.Visits L) (hfree : D.numFreeCircles = 0)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {a : Fin L.numComponents → ℤ} (hτ : L.HasTubeFramings τ a)
    {τ' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L'.numComponents → ℝ × ℂ → M} (g : L'.IsSurgeryGluing o τ' ψ σ)
    (e : Fin L'.numComponents → Fin L.numComponents) (hτe : ∀ j, τ' j = τ (e j))
    (v₀ : Fin D.numCrossings × Bool) (he : range e = {V.comp v₀}ᶜ) (f : D.Component → ℤ)
    (hf : ∀ v, f (D.componentAt v) = a (V.comp v)) :
    ∃ (x : ↥(ψ '' (toSphereThree '' range (L.curve (V.comp v₀))))ᶜ)
      (h : Fin D.numCrossings × Fin 4 → FundamentalGroup _ x),
      D.IsSurgeredGroup (D.componentAt v₀) f h := by
  classical
  have := g.t2Space
  set k := V.comp v₀
  set Z : Set SphereThree := toSphereThree '' range (L.curve k)
  have hcurve : ∀ j, L'.curve j = L.curve (e j) := fun j => funext fun t =>
    (g.tubes.core j t).symm.trans ((hτe j ▸ hτ.1.core (e j) t :))
  have hej : ∀ j, e j ≠ k := fun j => by simpa using he.subset (mem_range_self j)
  have himg : L'.sphereImage ∪ Z = L.sphereImage := by
    simp only [Z, Link.sphereImage, Link.image, image_iUnion, hcurve]
    refine subset_antisymm (union_subset (iUnion_subset fun j => subset_iUnion_of_subset (e j)
      subset_rfl) (subset_iUnion_of_subset k subset_rfl)) (iUnion_subset fun i => ?_)
    rcases eq_or_ne i k with rfl | hi
    · exact subset_union_right
    · obtain ⟨j, rfl⟩ := he.symm.subset (mem_compl_singleton_iff.2 hi)
      exact (subset_iUnion (fun j => toSphereThree '' range (L.curve (e j))) j).trans
        subset_union_left
  have hZd : Disjoint Z L'.sphereImage := disjoint_left.2 fun q => by
    rintro ⟨_, ⟨s, rfl⟩, rfl⟩ h
    obtain ⟨j, t, h⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 h)
    exact hej j (L.eq_imp _ _ _ _ ((congrFun (hcurve j) t).symm.trans h)).1
  have hZc : IsCompact Z := (Function.Periodic.compact_of_continuous
    (L.periodic k) one_ne_zero (L.smooth k).continuous).image continuous_toSphereThree
  obtain ⟨ι, hι, hιb⟩ := Link.exists_complementMap_eq himg
  have : PathConnectedSpace ↥(L'.sphereImage ∪ Z)ᶜ := by
    rw [himg]
    exact L.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x₀, hx₀⟩ := L.isPathConnected_upperRegion.nonempty
  obtain ⟨e₀, gμ, -, hgμ, he₀, -⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  let F := (g.offSetMap hZd).comp ι
  let Φ := FundamentalGroup.map F x₀
  have hΦ : ∀ b, Φ b = FundamentalGroup.map (g.offSetMap hZd) (ι x₀)
      (FundamentalGroup.map ι x₀ b) := fundamentalGroup_map_comp _ _
  refine ⟨F x₀, fun x => Φ (gμ x), ?_⟩
  have hlab := V.isWirtingerLabelling_meridian hx₀ hgμ
  have hmem : ∀ i t (r : ℝ), r ≠ 0 → τ i (t, (r : ℂ)) ∈ L.complement := fun i t r hr h => by
    obtain ⟨i', s, h⟩ := mem_iUnion.1 h
    rw [← hτ.1.core] at h
    exact hr (Complex.ofReal_eq_zero.1 (hτ.1.eq_imp _ _ _ _ h).2.1.symm)
  have hper : ∀ i (r : ℝ), τ i (1, (r : ℂ)) = τ i (0, (r : ℂ)) := fun i r => by
    simpa using hτ.1.periodic i 0 (r : ℂ)
  let l₀ : ∀ i (r : ℝ) (hr : r ≠ 0), Path (⟨τ i (0, (r : ℂ)), hmem i 0 r hr⟩ : ↥L.complement)
      ⟨τ i (0, (r : ℂ)), hmem i 0 r hr⟩ := fun i r hr =>
    { toFun := fun t => ⟨τ i ((t : ℝ), (r : ℂ)), hmem i t r hr⟩
      continuous_toFun := ((hτ.1.smooth i).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk fun t => hmem i t.1 r hr
      source' := rfl
      target' := Subtype.ext (hper i r) }
  have hvisit : ∀ i, ∃ v, V.comp v = i := fun i => by
    by_contra h
    push Not at h
    have : Nonempty {i : Fin L.numComponents // ∀ x, (V.strand x).1 ≠ i} := ⟨⟨i, h⟩⟩
    exact (Nat.card_pos.ne' (V.free.symm.trans hfree))
  -- the kernel from the tubes of small radius
  have key : ∀ {H : Type} [Group H] (φ₀ : FundamentalGroup ↥L.complement x₀ →* H),
      (∀ v, D.componentAt v ≠ D.componentAt v₀ →
        D.framedLongitude (fun x => φ₀ (gμ x)) f v = 1) →
      Function.Surjective (FundamentalGroup.map (g.offSetMap hZd) (ι x₀)) ∧
        ∃ χ : FundamentalGroup ↥(ψ '' Z)ᶜ (F x₀) →* H, ∀ b, χ (Φ b) = φ₀ b := by
    intro H _ φ₀ hφ₀
    let E := MulEquiv.ofBijective _ (hιb x₀)
    refine (g.exists_hom_offSet hZc.isClosed hZd (ι x₀) (φ₀.comp E.symm.toMonoidHom)
      fun j => ?_).imp id fun ⟨χ, hχ⟩ => ⟨χ, fun b => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) y c l hl
      have hl' : ∀ t : unitInterval, (l t).1 = (ι (l₀ (e j) r hr.ne' t)).1 := fun t => by
        rw [hι, hl t, hτe]
        rfl
      obtain rfl : y = ι ⟨τ (e j) (0, (r : ℂ)), hmem _ 0 r hr.ne'⟩ :=
        l.source.symm.trans ((Subtype.ext (hl' 0)).trans (congrArg ι (l₀ _ r hr.ne').source))
      have hll : l = (l₀ (e j) r hr.ne').map ι.continuous :=
        Path.ext (funext fun t => Subtype.ext (hl' t))
      let c₀ := PathConnectedSpace.somePath x₀
        (⟨τ (e j) (0, (r : ℂ)), hmem _ 0 r hr.ne'⟩ : ↥L.complement)
      obtain ⟨v, hv⟩ := hvisit (e j)
      have hne : D.componentAt v ≠ D.componentAt v₀ := fun h =>
        hej j (hv.symm.trans (V.componentAt_eq_iff.1 h))
      have h1 : IsConj (FundamentalGroup.map ι x₀ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((c₀.trans (l₀ (e j) r hr.ne')).trans c₀.symm))))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) := by
        rw [fromPath_conj_eq_equivOfPath, fromPath_conj_eq_equivOfPath, map_equivOfPath, hll]
        exact isConj_equivOfPath _ _ _
      have h2 := φ₀.map_isConj (V.isConj_framedLongitude hτ hx₀ hgμ f v (hf v) hr c₀
        (l₀ _ r hr.ne') fun _ => by rw [hv]; rfl)
      rw [map_framedLongitude, hφ₀ v hne, isConj_one_right] at h2
      have h3 := (φ₀.comp E.symm.toMonoidHom).map_isConj h1
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        show E.symm (FundamentalGroup.map ι x₀ _) = _ from E.symm_apply_apply _, h2,
        isConj_one_right] at h3
      exact h3
    · rw [hΦ, hχ]
      exact congrArg φ₀ (E.symm_apply_apply b)
  refine ⟨⟨fun x => congrArg Φ (hlab.edge x), fun c => congrArg Φ (hlab.upper c), fun c => by
    rw [hlab.lower c]; split_ifs <;> rw [map_mul, map_mul, map_inv]⟩,
    ?_, fun v hv => ?_, fun H _ w hw hlong => ?_⟩
  · have hs : Function.Surjective Φ := fun b => by
      obtain ⟨b', rfl⟩ := (key (H := Unit) 1 fun _ _ => rfl).1 b
      obtain ⟨b'', rfl⟩ := (hιb x₀).2 b'
      exact ⟨b'', hΦ b''⟩
    rw [show (range fun x => Φ (gμ x)) = Φ '' range gμ from range_comp _ _,
      ← MonoidHom.map_closure, ← MonoidHom.range_eq_top.2 hs, MonoidHom.range_eq_map]
    congr 1
    refine Subgroup.map_injective (f := e₀.toMonoidHom) e₀.injective ?_
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ e₀.surjective, ← range_comp,
      show e₀.toMonoidHom ∘ gμ = D.arcGen from funext he₀]
    refine eq_top_iff.2 (PresentedGroup.closure_range_of D.wirtingerRels ▸ ?_)
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x | i, rfl⟩
    · exact Subgroup.subset_closure ⟨x, rfl⟩
    · exact (hfree ▸ i).elim0
  · have hv' : V.comp v ≠ k := fun h => hv (V.componentAt_eq_iff.2 h)
    obtain ⟨j, hj⟩ := he.symm.subset (mem_compl_singleton_iff.2 hv')
    have hZsub : Z ⊆ L'.sphereImageᶜ := fun z hz => disjoint_left.1 hZd hz
    have hσc : Continuous (σ j) := continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph j p).contMDiffAt.continuousAt
    have hX : IsOpen ((fun z : ℂ => σ j (0, z)) ⁻¹' (ψ '' Z)ᶜ) :=
      (hZc.image_of_continuousOn fun q hq => (g.exterior_localDiffeomorph q
        (hZsub hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed.isOpen_compl.preimage
        (hσc.comp (by fun_prop))
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hX 0 fun ⟨z, hz, h⟩ =>
      g.core_notMem j 0 ⟨z, hZsub hz, h⟩
    have hr : 0 < ρ / 2 := by positivity
    let Dj : C(↥(closedBall (0 : ℂ) (ρ / 2)), ↥(ψ '' Z)ᶜ) :=
      ⟨fun z => ⟨σ j (0, z.1), hball ((closedBall_subset_ball (by linarith)) z.2)⟩,
        (hσc.comp (by fun_prop)).subtype_mk _⟩
    have hu : ∀ t : ℝ, ((ρ / 2 : ℝ) : ℂ) * unitPoint t ∈ closedBall (0 : ℂ) (ρ / 2) := fun t => by
      simp [unitPoint, abs_of_pos hρ, Complex.norm_exp]
    let q : Path (⟨_, hu 0⟩ : ↥(closedBall (0 : ℂ) (ρ / 2))) ⟨_, hu 0⟩ :=
      { toFun := fun t => ⟨_, hu t⟩
        continuous_toFun := (by unfold unitPoint; fun_prop : Continuous
          fun t : unitInterval => ((ρ / 2 : ℝ) : ℂ) * unitPoint t).subtype_mk fun t => hu t
        source' := rfl
        target' := Subtype.ext (by simp [unitPoint]) }
    let c₀ := PathConnectedSpace.somePath x₀
      (⟨τ (V.comp v) (0, ((ρ / 2 : ℝ) : ℂ)), hmem _ 0 _ hr.ne'⟩ : ↥L.complement)
    have h2 := Φ.map_isConj (V.isConj_framedLongitude hτ hx₀ hgμ f v (hf v) hr c₀
      (l₀ _ _ hr.ne') fun _ => rfl)
    rw [map_framedLongitude] at h2
    refine isConj_one_left.1 (h2.trans ?_)
    have hsame : ∀ t : unitInterval, Dj (q t) = F (l₀ (V.comp v) (ρ / 2) hr.ne' t) := fun t => by
      refine Subtype.ext ?_
      show σ j (0, ((ρ / 2 : ℝ) : ℂ) * unitPoint t) = ψ (ι _).1
      rw [hι, g.gluing j 0 t _ hr, hτe, hj]
      simp [l₀, unitPoint]
    rw [fromPath_conj_eq_equivOfPath]
    show IsConj (FundamentalGroup.map F x₀ _) 1
    rw [map_equivOfPath, show FundamentalGroup.map F _ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (l₀ (V.comp v) (ρ / 2) hr.ne'))) = 1 from ?_, map_one]
    have h3 := fromPath_map_eq_one_of_closedBall hr.le Dj q
    have hq : (l₀ (V.comp v) (ρ / 2) hr.ne').map F.continuous =
        (q.map Dj.continuous).cast (by simpa using (hsame 0).symm)
          (by simpa using (hsame 0).symm) :=
      Path.ext (funext fun t => (hsame t).symm)
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((l₀ (V.comp v) (ρ / 2) hr.ne').map F.continuous)) = 1
    rw [hq]
    have key' : ∀ {y y' : ↥(ψ '' Z)ᶜ} (h : y' = y) (p : Path y y),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1 →
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.cast h h)) = 1 := by
      rintro y _ rfl p hp
      exact hp
    exact key' _ _ h3
  · obtain ⟨-, χ, hχ⟩ := key ((hw.hom fun i => (hfree ▸ i).elim0).comp e₀.toMonoidHom)
      (fun v hv => by simpa [he₀] using hlong v hv)
    exact ⟨χ, fun x => by simp [hχ, he₀]⟩

end LinkDiagram.Visits

open Link.IsOpenTubeFamily in
/-- For a pair presentation whose link has a diagram without free circles the complement of the
knot has the surgered group of the diagram, for the framings of the presentation. -/
theorem IsPairPresentation.exists_isSurgeredGroup {M : OrientedHomologySphere} {K : Set M.carrier}
    {L : Link} {k₀ : Fin L.numComponents} {f : Fin L.numComponents → ℤ}
    (h : IsPairPresentation M K L k₀ f) {D : LinkDiagram} (V : D.Visits L)
    (hfree : D.numFreeCircles = 0) {v₀ : Fin D.numCrossings × Bool} (hv₀ : V.comp v₀ = k₀)
    (fD : D.Component → ℤ) (hf : ∀ v, fD (D.componentAt v) = f (V.comp v)) :
    ∃ (x : ↥Kᶜ) (g : Fin D.numCrossings × Fin 4 → FundamentalGroup _ x),
      D.IsSurgeredGroup (D.componentAt v₀) fD g := by
  obtain ⟨T, ψ, σ, hT, -, g, rfl⟩ := h.gluing
  subst hv₀
  have e : coreCircle (sphereTube T (V.comp v₀)) =
      toSphereThree '' range (L.curve (V.comp v₀)) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, congrArg toSphereThree (hT.1.core _ _).symm⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(Link.tubeCover (t, 0)).1, congrArg toSphereThree
        ((Link.onSolidTorus_tubeCover (hT.1.periodic _) (t, 0)).trans (hT.1.core _ _))⟩
  rw [e]
  refine V.exists_isSurgeredGroup hfree hT g _ (fun _ => rfl) v₀ ?_ fD hf
  exact (Finset.range_orderEmbOfFin _ rfl).trans
    (by ext i; simp [Link.otherComponents] :
      ((L.otherComponents (V.comp v₀) : Finset _) : Set _) = {V.comp v₀}ᶜ)

end Canon

end
