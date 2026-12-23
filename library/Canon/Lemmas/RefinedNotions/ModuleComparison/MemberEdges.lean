import Canon.Lemmas.ComplementaryLemmas.Operad.TrivialFibration
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.RefinedNotions.ModuleComparison.EdgeSquare

/-!
# Edges of a family given by their members

In a coCartesian family of symmetric monoidal infinity-categories edges between the members of two
objects over one vertex of the base are the members of an edge between these objects.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `RefinedNotions.exists_edge_of_members`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

namespace RefinedNotions

/-- Two edges form a square in the product. -/
theorem isEdgeSquare_prod {A B : SSet.{u}} (a : A _⦋1⦌) (b : B _⦋1⦌) :
    IsEdgeSquare (X := A ⊗ B) (A.σ 0 (A.δ 1 a), b) (a, B.σ 0 (B.δ 0 b)) (a, B.σ 0 (B.δ 1 b))
      (A.σ 0 (A.δ 0 a), b) := by
  have hσ₀ {Z : SSet.{u}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) :=
    δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) z
  have hσ₁ {Z : SSet.{u}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 1 z) = Z.σ 0 (Z.δ 0 z) :=
    δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl z
  exact ⟨(A.σ 0 a, B.σ 1 b), (A.σ 1 a, B.σ 0 b),
    congrArg₂ Prod.mk (hσ₀ a) (δ_comp_σ_succ_apply 1 b),
    congrArg₂ Prod.mk (δ_comp_σ_self_apply 0 a) (hσ₁ b),
    congrArg₂ Prod.mk ((δ_comp_σ_self_apply 1 a).trans (δ_comp_σ_succ_apply 0 a).symm)
      ((δ_comp_σ_succ_apply 0 b).trans (δ_comp_σ_self_apply 1 b).symm),
    congrArg₂ Prod.mk (δ_comp_σ_succ_apply 1 a) (hσ₀ b),
    congrArg₂ Prod.mk (hσ₁ a) (δ_comp_σ_self_apply 0 b)⟩

variable {X S : SSet.{u}} [Quasicategory S]

/-- CoCartesian edges out of one object over the rays of a star are a coCartesian section. -/
theorem exists_star_section {p : X ⟶ S} (hp : InnerFibration p) {n : ℕ} {w : Star.{u} n ⟶ S}
    {x : X _⦋0⦌} (hx : p.app _ x = w.app _ (Star.centre n)) {b : Fin n → X _⦋1⦌}
    (hb : ∀ i, IsCoCartesianEdge p (b i))
    (hbp : ∀ i, p.app _ (b i) = w.app _ (Star.rayEdge i).edge) (hbx : ∀ i, X.δ 1 (b i) = x) :
    ∃ a : (Star.sections p w) _⦋0⦌,
      (familiesMap p (fst (Star.{u} n) Δ[0] ≫ w)).app _ (Star.centre n, a) = x ∧
      ∀ i, (familiesMap p (fst (Star.{u} n) Δ[0] ≫ w)).app _
        ((Star.rayEdge i).edge, (Star.sections p w).σ 0 a) = b i := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₀ : ∀ i, ι₀ ≫ snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (b i) = SSet.const x := fun i => by
    rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, hbx]
  let φ : Star.{u} n ⊗ Δ[0] ⟶ X := Star.desc (SSet.const x) _ h₀
  have hray : ∀ i, Star.alongRay φ i = snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (b i) :=
    Star.ray_desc _ _ h₀
  have hc : ∀ i t, SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ Star.alongRay φ i) = b i :=
    fun i t => by rw [hray]; exact component_snd_yonedaEquiv_symm _ t
  obtain ⟨a, ha⟩ := Star.exists_sections_hom hp φ (Star.comp_eq_fst_comp
    (by rw [Star.centre_desc, const_comp, hx])
    fun i => by
      rw [hray, Category.assoc]
      refine congrArg (snd Δ[0] Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hbp, SSet.yonedaEquiv_comp]
      rfl) fun i t => (hc i t).symm ▸ hb i
  refine ⟨a.app _ pt, ?_, fun i => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌))
      ((Star.centre n, pt) : (Star.{u} n ⊗ Δ[0]) _⦋0⦌)).trans ?_
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (Star.centre_desc (SSet.const x) _ h₀) (op ⦋0⦌)) pt).trans (const_app_zero _ _))
    exact congrArg (fun z => φ.app (op ⦋0⦌) (z, pt)) (const_app_zero (Star.centre n) pt).symm
  · rw [← σ_naturality_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋1⦌))
      (((Star.rayEdge i).edge, (Δ[0] : SSet.{u}).σ 0 pt) : (Star.{u} n ⊗ Δ[0]) _⦋1⦌)).trans ?_
    exact (Star.component_alongRay φ i pt).symm.trans (hc i pt)

/-- **Edges between members come from an edge.** -/
theorem exists_edge_of_members {p : X ⟶ S ⊗ NFin.{u}} (hp : IsCoCartesianFamily p) {s : S _⦋0⦌}
    {n : ℕ} {x x' : X _⦋0⦌} (hx : p.app _ x = (s, NFin.pt n)) (hx' : p.app _ x' = (s, NFin.pt n))
    {b b' u : Fin n → X _⦋1⦌} (hb : ∀ i, IsCoCartesianEdge p (b i))
    (hb' : ∀ i, IsCoCartesianEdge p (b' i))
    (hbp : ∀ i, p.app _ (b i) = (S.σ 0 s, (NFin.rho n i).edge))
    (hbp' : ∀ i, p.app _ (b' i) = (S.σ 0 s, (NFin.rho n i).edge))
    (hbx : ∀ i, X.δ 1 (b i) = x) (hbx' : ∀ i, X.δ 1 (b' i) = x')
    (hup : ∀ i, p.app _ (u i) = (S.σ 0 s, NFin.{u}.σ 0 (NFin.pt 1)))
    (hu : ∀ i, X.δ 1 (u i) = X.δ 0 (b' i)) (hu' : ∀ i, X.δ 0 (u i) = X.δ 0 (b i)) :
    ∃ v : X _⦋1⦌, X.δ 1 v = x' ∧ X.δ 0 v = x ∧
      p.app _ v = (S.σ 0 s, NFin.{u}.σ 0 (NFin.pt n)) ∧ ∀ i, IsEdgeSquare v (b i) (b' i) (u i) := by
  have := quasicategory_tensor_NFin S
  let w : Star.{u} n ⟶ S ⊗ NFin.{u} := lift (SSet.const s) (Star.rhoMap n)
  have hE := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hp.1.1
    (hp.isStablyExtendable_leaves n s)
  have hwc : w.app _ (Star.centre n) = (s, NFin.pt n) :=
    congrArg₂ Prod.mk (const_app_zero s (Star.centre n)) (Star.rhoMap_centre n)
  have hwr : ∀ i, w.app _ (Star.rayEdge i).edge = (S.σ 0 s, (NFin.rho n i).edge) := fun i =>
    congrArg₂ Prod.mk (const_app_one s (Star.rayEdge i).edge) (Star.rhoMap_rayEdge i)
  have hwl : ∀ i, w.app _ (Star.leaf i) = (s, NFin.pt 1) := fun i =>
    congrArg₂ Prod.mk (const_app_zero s (Star.leaf i)) (Star.rhoMap_leaf i)
  obtain ⟨a, ha, hab⟩ := exists_star_section hp.1.1 (hx.trans hwc.symm) hb
    (fun i => (hbp i).trans (hwr i).symm) hbx
  obtain ⟨a', ha', hab'⟩ := exists_star_section hp.1.1 (hx'.trans hwc.symm) hb'
    (fun i => (hbp' i).trans (hwr i).symm) hbx'
  let F := familiesMap p (fst (Star.{u} n) Δ[0] ≫ w)
  have hF : ∀ {m} (r : (Star.{u} n) _⦋m⦌) (c : (Star.sections p w) _⦋m⦌),
      p.app _ (F.app _ (r, c)) = w.app _ r := fun {m} r c =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (familiesMap_comp (q := p)
      (g := fst (Star.{u} n) Δ[0] ≫ w)) (op ⦋m⦌)) ((r, c) : (Star.{u} n ⊗ _) _⦋m⦌)
  let P : Fin n → SSet.{u} := fun i => fibre p (w.app _ (Star.leaf i))
  let u' (i : Fin n) : (P i) _⦋1⦌ :=
    ⟨u i, mem_fibre_of_app_eq (SimplexCategory.σ 0)
      ((hup i).trans (congrArg ((S ⊗ NFin.{u}).σ 0) (hwl i).symm :))⟩
  let g : (∏ᶜ P) _⦋1⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (u' i))
  have hg : ∀ i, (Pi.π P i).app _ g = u' i := fun i => by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have hev : ∀ {m} (i : Fin n) (c : (Star.sections p w) _⦋m⦌),
      ((Pi.π P i).app _ ((Star.evalLeaves p w).app _ c)).1 =
        F.app _ ((SSet.const (Star.leaf i) : Star.sections p w ⟶ Star.{u} n).app _ c, c) :=
    fun {m} i c => congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Pi.lift_π (fun i => Star.evalVertex p w (Star.leaf i)) i) (op ⦋m⦌)) c)
  have hend : ∀ (i : Fin n) (c : (Star.sections p w) _⦋0⦌) (d : X _⦋1⦌),
      F.app _ ((Star.rayEdge i).edge, (Star.sections p w).σ 0 c) = d →
        ((Pi.π P i).app _ ((Star.evalLeaves p w).app _ c)).1 = X.δ 0 d := by
    rintro i c _ rfl
    refine (hev i c).trans (Eq.trans ?_ (δ_naturality_apply F 0 ((Star.rayEdge i).edge,
      (Star.sections p w).σ 0 c)))
    exact congrArg (F.app _) (congrArg₂ Prod.mk ((const_app_zero _ c).trans
      (Star.rayEdge i).tgt_eq.symm) (δ_comp_σ_self_apply 0 c).symm)
  obtain ⟨e, he₁, he₀, heg⟩ := ComplementaryLemmas.exists_edge_of_trivialFibrations hE (g := g) (x := a')
    (y := a) (piSimplex_ext fun i => Subtype.ext (by
      rw [δ_naturality_apply, hg, hend i a' _ (hab' i)]
      exact hu i)) (piSimplex_ext fun i => Subtype.ext (by
      rw [δ_naturality_apply, hg, hend i a _ (hab i)]
      exact hu' i))
  refine ⟨F.app _ ((Star.{u} n).σ 0 (Star.centre n), e), ?_, ?_, ?_, fun i => ?_⟩
  · refine (δ_naturality_apply F 1 ((Star.{u} n).σ 0 (Star.centre n), e)).symm.trans
      (Eq.trans ?_ ha')
    exact congrArg (F.app _) (congrArg₂ Prod.mk
      (δ_comp_σ_succ_apply 0 (Star.centre.{u} n)) he₁)
  · refine (δ_naturality_apply F 0 ((Star.{u} n).σ 0 (Star.centre n), e)).symm.trans
      (Eq.trans ?_ ha)
    exact congrArg (F.app _) (congrArg₂ Prod.mk
      (δ_comp_σ_self_apply 0 (Star.centre.{u} n)) he₀)
  · rw [hF, σ_naturality_apply, hwc]
    rfl
  · have h := (isEdgeSquare_prod (Star.rayEdge i).edge e).map F
    rw [he₀, he₁, hab, hab', (Star.rayEdge i).src_eq, (Star.rayEdge i).tgt_eq] at h
    refine (congrArg (IsEdgeSquare _ _ _) ?_).mp h
    refine Eq.trans ?_ (congrArg Subtype.val (hg i))
    rw [← heg, hev]
    exact congrArg (F.app _) (congrArg₂ Prod.mk (const_app_one _ _).symm rfl)

end RefinedNotions
