/-
Base change of sections along gluing maps from test germs.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPoint
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSquare
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.OppositeSection

/-!
# Base change of sections along gluing

Where a gluing map with a new point on a piece meets a section, it meets it once, in the section
of the piece.  A transversal point of the square gives the test germ, so the class of the section
pulls back to the push-forward of one from the section of the piece, with coefficient one.

Route: `pullback_eq_sum_of_tests` for one piece, with no small set as the maps are injective.

## Main results

* `pullback_eq_of_sectionSquare`: the base change along one gluing map.
* `sectionBaseChange_of_isDeligneMumford`: the classes of sections pull back along gluing.
* `psiGluingFacts_of_isDeligneMumford`: so relabelling and gluing respect the cotangent classes.
-/

open Function Set AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]
  {g g' g₁ g₂ m n₁ n₂ : ℕ}

/-- **The class of a section pulls back along a gluing map meeting it once.** -/
theorem pullback_eq_of_sectionSquare (hM : M.IsDeligneMumford) (he : IsGluingHomeomorph M e)
    (A : FamilyAtlases M e) (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    {X Z : Type 1} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] {dX k : ℕ}
    (hdX : dX + 1 = 3 * g + (m + 2) - 3) (hk : k + 2 = 3 * g + (m + 2) - 3)
    {wX : X → ℕ} {chartX : X → OrbifoldChart dX X} (hX : IsOrbifoldAtlas wX chartX)
    {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart k Z} (hZ : IsOrbifoldAtlas wZ chartZ)
    {f : C(X, M.space g (m + 2))} {η : C(Z, M.space g (m + 1))} {q : C(Z, X)}
    (hsq : (sectionMap M i pt).comp η = f.comp q)
    (hcov : ∀ x p, f x = sectionMap M i pt p → ∃ z, q z = x ∧ η z = p) (hq : Injective q)
    (F : GluingPresentation (e g (m + 2)) wX chartX f) (hF : F.joins.ncard = 1)
    (Q : GluingPresentation (e g (m + 2)) wZ chartZ ((sectionMap M i pt).comp η))
    (hQ : Q.joins.ncard = 2) (hw : ∀ z, wX (q z) = wZ z)
    (hone : ∀ z, 1 ≤ moduliNodes (e g (m + 1) (η z)))
    (hsmooth : ∃ z, moduliNodes (e g (m + 1) (η z)) = 1)
    {D : ComplexCohomology (M.space g (m + 2))} {γ : ComplexCohomology X}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (hγ : IsPushforward q hZ.integral hX.integral 1 γ) :
    ComplexCohomology.pullback f D = γ := by
  obtain ⟨z, ⟨T⟩⟩ := exists_transversalPoint_sectionSquare he A hs i pt hdX hk hsq
    (fun x p h => (hcov x p h).imp fun _ h' => h'.2) hq F hF Q hQ hw hone hsmooth
  have := connectedSpace_space hM hs
  have := connectedSpace_space hM (g := g) (n := m + 2) (by omega)
  have hsq' : ∀ z, sectionMap M i pt (η z) = f (q z) := DFunLike.congr_fun hsq
  have htest : ∀ u : Unit, HasUnitTest hX (A.isAtlas g (m + 2)) (A.isAtlas g (m + 1))
      (fun _ : Unit => hZ) f (sectionMap M i pt) (fun _ => η.prodMk q) ∅ u := fun u =>
    T.hasUnitTest (Z' := fun _ : Unit => Z) (i := u) (q' := fun _ => η) (η' := fun _ => q)
      (A.isAtlas g (m + 1)) (A.isAtlas g (m + 2)) hX (fun _ => hZ) (by omega) (by omega) hsq'
      isClosed_empty (notMem_empty _) fun j hj => absurd (Subsingleton.elim j u) hj
  have hcov' : ∀ x y, f x = sectionMap M i pt y → ∃ (_ : Unit) (z : Z), η z = y ∧ q z = x :=
    fun x y h => ⟨(), (hcov x y h).imp fun _ h' => h'.symm⟩
  have hβ : IsPushforward (sectionMap M i pt) (A.isAtlas g (m + 1)).integral
      (A.isAtlas g (m + 2)).integral 1 D := by
    rw [A.integral_eq g (m + 1) hs, A.integral_eq g (m + 2) (by omega)]
    exact hD
  have hγ' : ∀ _ : Unit, IsPushforward q hZ.integral hX.integral
      (ComplexCohomology.pullback η 1) γ := fun _ => by rwa [map_one]
  have hκ := (A.isAtlas g (m + 2)).integral_prod hX
  rcases eq_or_ne k 0 with hk0 | hk0
  · subst hk0
    have := hZ.subsingleton_of_dim_zero
    obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
    have hmain := pullback_eq_sum_of_tests_points (Z := fun _ : Unit => Z) hX (A.isAtlas g (m + 2))
      (A.isAtlas g (m + 1)) (fun _ => hZ) (fun _ => z₀) (by omega) (by omega) rfl hκ (by omega)
      hcov' htest hβ (γ := fun _ => γ) hγ'
    rwa [finsum_unique] at hmain
  · have hmain := pullback_eq_sum_of_tests (Z := fun _ : Unit => Z) hX (A.isAtlas g (m + 2))
      (A.isAtlas g (m + 1)) (fun _ => hZ) (by omega) (by omega) hk0 hκ (by omega)
      (fun _ z => (hsq' z).symm) hcov' isClosed_empty
      (fun _ j z z' _ _ h => by rw [Subsingleton.elim j (), hq h])
      ⟨∅, by simp, by simp⟩ (fun _ => ⟨∅, by simp, by simp⟩) htest hβ (γ := fun _ => γ) hγ'
    rwa [finsum_unique] at hmain

/-- The section on the first piece. -/
private theorem pullback_glueSepLeft (hM : M.IsDeligneMumford) (he : IsGluingHomeomorph M e)
    (A : FamilyAtlases M e) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₁) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (m + 2))} {D' : ComplexCohomology (M.space g₁ (n₁ + 2))}
    (hD : IsPushforward (sectionMap M (g := g) (Fin.cast h' (Fin.castAdd n₂ i)) pt)
      (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (hD' : IsPushforward (sectionMap M (g := g₁) i.castSucc pt) (M.integral g₁ (n₁ + 1))
      (M.integral g₁ (n₁ + 2)) 1 D') :
    ComplexCohomology.pullback (glueSepLeft M h h') D =
      ComplexCohomology.pullback (ContinuousMap.fst :
        C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 2))) D' := by
  have h₁' : 2 < 2 * g₁ + (n₁ + 2) := by omega
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₁'
  have := connectedSpace_space hM h₂
  let gs : Bool → ℕ := fun b => cond b g₂ g₁
  let ns : Bool → ℕ := fun b => cond b n₂ n₁
  have hX : ClassProduct _ _ gs (fun b => cond b (n₂ + 1) (n₁ + 2)) _ :=
    A.classProduct_pair (Bool.forall_bool.2 ⟨h₁', h₂⟩) rfl
  have hZ : ClassProduct _ _ gs (fun b => ns b + 1) _ :=
    A.classProduct_pair (Bool.forall_bool.2 ⟨h₁, h₂⟩) rfl
  obtain ⟨F, hF⟩ := exists_gluingPresentation_of_gluings (e g (m + 2)) (glueSepLeft M h h')
    {s(⟨false, (Fin.last n₁).castSucc⟩, ⟨true, Fin.last n₂⟩)} (leftLeg h') hX fun Cs => by
      obtain ⟨C, hC⟩ := exists_mk_eq (e g (m + 2) (glueSepLeft M h h'
        ((e g₁ (n₁ + 2)).symm (.mk (Cs false)), (e g₂ (n₂ + 1)).symm (.mk (Cs true)))))
      refine ⟨C, ?_, hC.symm⟩
      have hCs : twoPieces (Cs false) (Cs true) = Cs := funext fun b => by cases b <;> rfl
      rw [← hCs]
      refine (glueSepMap_left_mk_eq_iff h h' (by omega) _ _ C).1 (Eq.trans ?_ hC.symm)
      symm
      show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
        (n := m + 2) h (by omega) (M.relabel _ _, _))) = _
      rw [relabel_eq_relabelMap he.relabel, glueSep_eq_glueSepMap he.glueSep,
        relabel_eq_relabelMap he.relabel, ContinuousMap.id_apply, Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply]
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_section_comp (e g (m + 2)) (e g (m + 1)) _
    (sectionMap M (g := g) (Fin.cast h' (Fin.castAdd n₂ i)) pt)
    (apply_sectionMap_eq_moduliSection (relabel_eq_relabelMap he.relabel)
      (glueSep_eq_glueSepMap he.glueSep) _ pt) (M.glueSep (g₁ := g₁) (g₂ := g₂) h h').hom
    {s(⟨false, Fin.last n₁⟩, ⟨true, Fin.last n₂⟩)} (sepLeg ns h') hZ fun Cs => by
      obtain ⟨G, hG⟩ := exists_isGluing (isGluingPattern_sep gs ns h h') Cs
      exact ⟨G, hG, he.glueSep gs ns g (m + 1) h h' Cs G hG⟩
  refine pullback_eq_of_sectionSquare hM he A (by omega) _ pt (by omega) (by omega)
    (A.isAtlas_pairChart rfl)
    (A.isAtlas_pairChart rfl)
    (q := (sectionMap M i.castSucc pt).prodMap (ContinuousMap.id _))
    (sectionMap_comp_glueSep_left hM h h' i pt) (fun x p hxp => ?_)
    ((sectionMap_injective hM h₁ _ pt).prodMap injective_id) F (hF.trans (ncard_singleton _)) Q
    (hQ.trans (by rw [ncard_singleton])) (fun z => ?_) (fun z => ?_) ?_ hD ?_
  · obtain ⟨x', hx', hp⟩ := exists_of_glueSepLeft_eq_sectionMap hM h h' h₁ i pt hxp
    exact ⟨(x', x.2), Prod.ext hx'.symm rfl, hp.symm⟩
  · exact congrArg (· * _) (weight_sectionMap he A h₁ i.castSucc pt z.1)
  · rw [he.moduliNodes_glueSep]
    omega
  · obtain ⟨a, (ha : moduliNodes _ = 0)⟩ := (dense_smoothLocus M e g₁ (n₁ + 1)).nonempty
    obtain ⟨b, (hb : moduliNodes _ = 0)⟩ := (dense_smoothLocus M e g₂ (n₂ + 1)).nonempty
    exact ⟨(a, b), by rw [he.moduliNodes_glueSep, ha, hb]⟩
  · rw [A.integral_pairChart rfl hM h₁ h₂, A.integral_pairChart rfl hM h₁' h₂]
    simpa [pairClass] using isPushforward_prodMap (finiteDimensional_cohomology_space hM h₁')
      (pairIntegral_cross hM _ _ _ _) (pairIntegral_cross hM _ _ _ _)
      (integral_eq_zero_of_odd hM h₂) (integral_eq_zero_of_odd hM h₂) hD'
      (isPushforward_id (M.integral g₂ (n₂ + 1)) 1)

/-- The section on the second piece. -/
private theorem pullback_glueSepRight (hM : M.IsDeligneMumford) (he : IsGluingHomeomorph M e)
    (A : FamilyAtlases M e) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₂) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (m + 2))} {D' : ComplexCohomology (M.space g₂ (n₂ + 2))}
    (hD : IsPushforward (sectionMap M (g := g) (Fin.cast h' (Fin.natAdd n₁ i)) pt)
      (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (hD' : IsPushforward (sectionMap M (g := g₂) i.castSucc pt) (M.integral g₂ (n₂ + 1))
      (M.integral g₂ (n₂ + 2)) 1 D') :
    ComplexCohomology.pullback (glueSepRight M h h') D =
      ComplexCohomology.pullback (ContinuousMap.snd :
        C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₂ (n₂ + 2))) D' := by
  have h₂' : 2 < 2 * g₂ + (n₂ + 2) := by omega
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂'
  have := connectedSpace_space hM h₂
  let gs : Bool → ℕ := fun b => cond b g₂ g₁
  let ns : Bool → ℕ := fun b => cond b n₂ n₁
  have hX : ClassProduct _ _ gs (fun b => cond b (n₂ + 2) (n₁ + 1)) _ :=
    A.classProduct_pair (Bool.forall_bool.2 ⟨h₁, h₂'⟩) rfl
  have hZ : ClassProduct _ _ gs (fun b => ns b + 1) _ :=
    A.classProduct_pair (Bool.forall_bool.2 ⟨h₁, h₂⟩) rfl
  obtain ⟨F, hF⟩ := exists_gluingPresentation_of_gluings (e g (m + 2)) (glueSepRight M h h')
    {s(⟨false, Fin.last n₁⟩, ⟨true, (Fin.last n₂).castSucc⟩)} (rightLeg h') hX fun Cs => by
      obtain ⟨C, hC⟩ := exists_mk_eq (e g (m + 2) (glueSepRight M h h'
        ((e g₁ (n₁ + 1)).symm (.mk (Cs false)), (e g₂ (n₂ + 2)).symm (.mk (Cs true)))))
      refine ⟨C, ?_, hC.symm⟩
      have hCs : twoPieces (Cs false) (Cs true) = Cs := funext fun b => by cases b <;> rfl
      rw [← hCs]
      refine (glueSepMap_right_mk_eq_iff h h' (by omega) _ _ C).1 (Eq.trans ?_ hC.symm)
      symm
      show e g (m + 2) (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1)
        (n := m + 2) h (by omega) (_, M.relabel _ _)) = _
      rw [glueSep_eq_glueSepMap he.glueSep, relabel_eq_relabelMap he.relabel,
        ContinuousMap.id_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_section_comp (e g (m + 2)) (e g (m + 1)) _
    (sectionMap M (g := g) (Fin.cast h' (Fin.natAdd n₁ i)) pt)
    (apply_sectionMap_eq_moduliSection (relabel_eq_relabelMap he.relabel)
      (glueSep_eq_glueSepMap he.glueSep) _ pt) (M.glueSep (g₁ := g₁) (g₂ := g₂) h h').hom
    {s(⟨false, Fin.last n₁⟩, ⟨true, Fin.last n₂⟩)} (sepLeg ns h') hZ fun Cs => by
      obtain ⟨G, hG⟩ := exists_isGluing (isGluingPattern_sep gs ns h h') Cs
      exact ⟨G, hG, he.glueSep gs ns g (m + 1) h h' Cs G hG⟩
  refine pullback_eq_of_sectionSquare hM he A (by omega) _ pt (by omega) (by omega)
    (A.isAtlas_pairChart rfl)
    (A.isAtlas_pairChart rfl)
    (q := (ContinuousMap.id _).prodMap (sectionMap M i.castSucc pt))
    (sectionMap_comp_glueSep_right hM h h' i pt) (fun x p hxp => ?_)
    (injective_id.prodMap (sectionMap_injective hM h₂ _ pt)) F (hF.trans (ncard_singleton _)) Q
    (hQ.trans (by rw [ncard_singleton])) (fun z => ?_) (fun z => ?_) ?_ hD ?_
  · obtain ⟨y', hy', hp⟩ := exists_of_glueSepRight_eq_sectionMap hM h h' h₂ i pt hxp
    exact ⟨(x.1, y'), Prod.ext rfl hy'.symm, hp.symm⟩
  · exact congrArg (_ * ·) (weight_sectionMap he A h₂ i.castSucc pt z.2)
  · rw [he.moduliNodes_glueSep]
    omega
  · obtain ⟨a, (ha : moduliNodes _ = 0)⟩ := (dense_smoothLocus M e g₁ (n₁ + 1)).nonempty
    obtain ⟨b, (hb : moduliNodes _ = 0)⟩ := (dense_smoothLocus M e g₂ (n₂ + 1)).nonempty
    exact ⟨(a, b), by rw [he.moduliNodes_glueSep, ha, hb]⟩
  · rw [A.integral_pairChart rfl hM h₁ h₂, A.integral_pairChart rfl hM h₁ h₂']
    simpa [pairClass] using isPushforward_prodMap (finiteDimensional_cohomology_space hM h₁)
      (pairIntegral_cross hM _ _ _ _) (pairIntegral_cross hM _ _ _ _)
      (integral_eq_zero_of_odd hM h₂) (integral_eq_zero_of_odd hM h₂')
      (isPushforward_id (M.integral g₁ (n₁ + 1)) 1) hD'

/-- The section on the piece of a non-separating gluing. -/
private theorem pullback_glueNonsepNew (hM : M.IsDeligneMumford) (he : IsGluingHomeomorph M e)
    (A : FamilyAtlases M e) (h : g' + 1 = g) (hs : 2 < 2 * g' + (m + 1 + 2)) (i : Fin (m + 1))
    (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    {D' : ComplexCohomology (M.space g' (m + 2 + 2))}
    (hD : IsPushforward (sectionMap M (g := g) i pt) (M.integral g (m + 1))
      (M.integral g (m + 2)) 1 D)
    (hD' : IsPushforward (sectionMap M (g := g') (m := m + 2) i.castSucc.castSucc pt)
      (M.integral g' (m + 2 + 1)) (M.integral g' (m + 2 + 2)) 1 D') :
    ComplexCohomology.pullback (glueNonsepNew M (n := m + 1) h) D = D' := by
  have hs' : 2 < 2 * g' + (m + 2 + 2) := by omega
  have hs'' : 2 < 2 * g' + (m + 2 + 1) := by omega
  have := connectedSpace_space hM hs'
  have := connectedSpace_space hM hs''
  have hX : ClassProduct _ _ (fun _ : Unit => g') (fun _ => m + 2 + 2) _ :=
    ClassProduct.single (e g' (m + 2 + 2)) (A.isChartOf g' (m + 2 + 2) hs')
  have hZ : ClassProduct _ _ (fun _ : Unit => g') (fun _ => m + 1 + 2) _ :=
    ClassProduct.single (e g' (m + 1 + 2)) (A.isChartOf g' (m + 1 + 2) hs)
  obtain ⟨F, hF⟩ := exists_gluingPresentation_of_gluings (e g (m + 2))
    (glueNonsepNew M (n := m + 1) h)
    {s((⟨(), (Fin.last (m + 1)).castSucc.castSucc⟩ : Σ _ : Unit, Fin (m + 2 + 2)),
      ⟨(), (Fin.last (m + 2)).castSucc⟩)} (nonsepLeg (m + 1)) hX fun Cs => by
      obtain ⟨C, hC⟩ := exists_mk_eq (e g (m + 2) (glueNonsepNew M (n := m + 1) h
        ((e g' (m + 2 + 2)).symm (.mk (Cs ())))))
      refine ⟨C, ?_, hC.symm⟩
      refine (glueNonsepMap_new_mk_eq_iff h (Cs ()) C).1 (Eq.trans ?_ hC.symm)
      symm
      show e g (m + 2) (M.glueNonsep (g' := g') (n := m + 2) h (M.relabel _ _)) = _
      obtain ⟨B, hB⟩ := exists_mk_eq (relabelMap g'
        (Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 1 + 2))) (.mk (Cs ())))
      obtain ⟨G, hG⟩ := exists_isGluing (isGluingPattern_nonsep (n := m + 2) h) fun _ => B
      rw [← hB, glueNonsepMap_eq h hG, ← he.glueNonsep g g' (m + 2) h B G hG]
      congr 2
      exact (e g' (m + 2 + 2)).eq_symm_apply.2
        (by rw [relabel_eq_relabelMap he.relabel, Homeomorph.apply_symm_apply, hB])
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_section_comp (e g (m + 2)) (e g (m + 1)) i
    (sectionMap M (g := g) i pt) (apply_sectionMap_eq_moduliSection
      (relabel_eq_relabelMap he.relabel) (glueSep_eq_glueSepMap he.glueSep) i pt)
    (M.glueNonsep (g' := g') (n := m + 1) h).hom
    {s(⟨(), (Fin.last (m + 1)).castSucc⟩, ⟨(), Fin.last (m + 2)⟩)}
    (fun j => ⟨(), j.castSucc.castSucc⟩) hZ fun Cs => by
      obtain ⟨G, hG⟩ := exists_isGluing (isGluingPattern_nonsep (n := m + 1) h) Cs
      exact ⟨G, hG, he.glueNonsep g g' (m + 1) h (Cs ()) G hG⟩
  refine pullback_eq_of_sectionSquare hM he A (by omega) i pt (by omega) (by omega)
    (A.isAtlas g' (m + 2 + 2)) (A.isAtlas g' (m + 1 + 2))
    (q := sectionMap M (g := g') (m := m + 2) i.castSucc.castSucc pt)
    (sectionMap_comp_glueNonsep hM h i pt) (fun x p hxp => ?_)
    (sectionMap_injective hM hs'' _ pt) F (hF.trans (ncard_singleton _)) Q
    (hQ.trans (by rw [ncard_singleton])) (weight_sectionMap he A hs'' _ pt) (fun z => ?_) ?_ hD ?_
  · obtain ⟨z, hz, hp⟩ := exists_of_glueNonsepNew_eq_sectionMap hM h i pt hxp
    exact ⟨z, hz.symm, hp.symm⟩
  · rw [he.moduliNodes_glueNonsep]
    omega
  · obtain ⟨a, (ha : moduliNodes _ = 0)⟩ := (dense_smoothLocus M e g' (m + 1 + 2)).nonempty
    exact ⟨a, by rw [he.moduliNodes_glueNonsep, ha]⟩
  · rw [A.integral_eq g' (m + 1 + 2) hs, A.integral_eq g' (m + 2 + 2) hs']
    exact hD'

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **The classes of sections pull back along gluing.** -/
theorem sectionBaseChange_of_isDeligneMumford (hM : M.IsDeligneMumford) :
    SectionBaseChange M := by
  have : ∀ g n, CompactSpace (M.space g n) := compactSpace_space hM
  have : ∀ g n, T2Space (M.space g n) := fun g n =>
    have := t2Space g n
    let ⟨e, _⟩ := hM
    (e g n).symm.t2Space
  obtain ⟨e, he, ⟨A⟩⟩ := exists_familyAtlases M hM
  exact
    { left := fun g m g₁ n₁ g₂ n₂ h h' h₁ h₂ i pt D D' hD hD' =>
        pullback_glueSepLeft hM he A h h' h₁ h₂ i pt hD hD'
      right := fun g m g₁ n₁ g₂ n₂ h h' h₁ h₂ i pt D D' hD hD' =>
        pullback_glueSepRight hM he A h h' h₁ h₂ i pt hD hD'
      nonsep := fun g g' m h hs i pt D D' hD hD' =>
        pullback_glueNonsepNew hM he A h hs i pt hD hD' }

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **Relabelling and gluing respect the cotangent classes.** -/
theorem psiGluingFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : PsiGluingFacts M :=
  psiGluingFacts_of_sectionBaseChange hM (relabelFacts_of_isDeligneMumford hM)
    (fun _ _ hs _ hx => eq_zero_of_integral_mul hM hs hx) (sectionBaseChange_of_isDeligneMumford hM)

end StableMappingClass.Recon
