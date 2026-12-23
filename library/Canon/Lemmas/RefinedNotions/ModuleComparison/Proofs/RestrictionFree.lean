import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeGenerate
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.OnePositionColimits
import Canon.Lemmas.RefinedNotions.ModuleComparison.RestrictionAdjoint
import Canon.Lemmas.RefinedNotions.ModuleComparison.RestrictionAt

/-!
# Conservative restriction in a family and its free objects

Let restriction of a family to its member at `s₀` be conservative and preserve geometric
realisations on the single objects over `s`.  Then it does so on all tuples over `s`, and geometric
realisations generate these from the targets of coCartesian edges out of the member at `s₀`.

## Main results

* `RefinedNotions.IsFibreRestriction.isConservative_and_preserves_of_one`
* `RefinedNotions.IsFibreRestriction.mem_of_free`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

/-- Conservativity and the preservation of colimits pass along isomorphisms. -/
theorem isConservative_and_preserves_of_iso {K A B A' B' : SSet.{u}} {G : A ⟶ B} {G' : A' ⟶ B'}
    (a : A ≅ A') (b : B ≅ B') (h : a.hom ≫ G' = G ≫ b.hom)
    (hG : IsConservative G ∧ PreservesColimitsOfShape K G) :
    IsConservative G' ∧ PreservesColimitsOfShape K G' := by
  obtain rfl : G' = a.inv ≫ G ≫ b.hom := by rw [← h, a.inv_hom_id_assoc]
  refine ⟨fun x y e he => ?_, fun c x hc => ?_⟩
  · have h' : (a.inv ≫ G ≫ b.hom) ≫ b.inv = a.inv ≫ G := by simp
    have h₁ : IsInvertibleEdge ((e.map a.inv).map G) := isInvertibleEdge_of_edge_eq
      (f := (e.map (a.inv ≫ G ≫ b.hom)).map b.inv) (congrArg (fun φ => φ.app _ e.edge) h')
      (he.map _)
    exact isInvertibleEdge_of_edge_eq (f := (e.map a.inv).map a.hom)
      (congrArg (fun φ => φ.app _ e.edge) a.inv_hom_id) ((hG.1 _ h₁).map a.hom)
  · have := (hG.2 _ _ (hc.comp_iso a.symm)).comp_iso b
    rwa [Category.assoc, Category.assoc] at this

namespace IsFibreRestriction

variable {X S : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X}
  (h : IsFibreRestriction p s₀ R ρ) (hp : IsCoCartesianFamily p) {s : S _⦋0⦌}

include h hp

/-- **Restriction that is conservative and preserves geometric realisations on single objects** does
so on tuples. -/
theorem isConservative_and_preserves_of_one
    (hi : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → (p ≫ fst S NFin.{u}).app _ e = S.σ 0 s →
      NFin.IsInertEdge ((p ≫ snd S NFin.{u}).app _ e) →
        IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e))
    (hK : ∀ s, IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s))
    {G₁ : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) (NFin.pt 1)}
    (hG₁ : G₁ ≫ (fibre (familyFibreProj p s₀) (NFin.pt 1)).ι = (fibre p (s, NFin.pt 1)).ι ≫ R)
    (h₁ : IsConservative G₁ ∧ PreservesColimitsOfShape (NDelta.{u} 1) G₁)
    (n : ℕ) {G : (fibre p (s, NFin.pt n) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) (NFin.pt n)}
    (hG : G ≫ (fibre (familyFibreProj p s₀) (NFin.pt n)).ι = (fibre p (s, NFin.pt n)).ι ≫ R) :
    IsConservative G ∧ PreservesColimitsOfShape (NDelta.{u} 1) G := by
  let F := (fibre (p ≫ fst S NFin.{u}) s).ι ≫ R
  have hF : F ≫ familyFibreProj p s₀ = familyFibreProj p s := by
    rw [Category.assoc, h.comp_proj]
  have sp := isPullback_familyFibre p s
  have hj (m : ℕ) {G : (fibre p (s, NFin.pt m) : SSet.{u}) ⟶
      fibre (familyFibreProj p s₀) (NFin.pt m)}
      (hG : G ≫ (fibre (familyFibreProj p s₀) (NFin.pt m)).ι = (fibre p (s, NFin.pt m)).ι ≫ R) :
      ∃ j : (fibre (familyFibreProj p s) (NFin.pt m) : SSet.{u}) ≅ fibre p (s, NFin.pt m),
        j.hom ≫ G = fibreMap F hF (NFin.pt m) := by
    obtain ⟨j, hj⟩ := exists_fibre_iso_of_isPullback sp (s := NFin.pt m) (v := (s, NFin.pt m))
      (Prod.ext (by exact InfinityCat.const_app_vertex (X := NFin.{u}) s (NFin.pt m)) rfl)
    refine ⟨j, (cancel_mono (fibre (familyFibreProj p s₀) (NFin.pt m)).ι).1 ?_⟩
    rw [Category.assoc, hG, reassoc_of% hj]
    exact (Subcomplex.lift_ι _ _).symm
  have hFi (m : ℕ) (i : Fin m) (e : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) _⦋1⦌)
      (he : (familyFibreProj p s).app _ e = (NFin.rho m i).edge)
      (hec : IsCoCartesianEdge (familyFibreProj p s) e) :
      IsCoCartesianEdge (familyFibreProj p s₀) (F.app _ e) :=
    hi e.1 ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp.1 sp e).2 hec)
      (eq_σ_of_mem_fibre e.2) (he ▸ NFin.isInertEdge_rho m i)
  obtain ⟨j₁, hj₁⟩ := hj 1 hG₁
  obtain ⟨j, hj⟩ := hj n hG
  have hF₁ := isConservative_and_preserves_of_iso (G' := fibreMap F hF (NFin.pt 1)) j₁.symm
    (Iso.refl _) (by rw [← hj₁, Iso.symm_hom, j₁.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    h₁
  exact isConservative_and_preserves_of_iso j (Iso.refl _) (hj.trans (Category.comp_id _).symm)
    ⟨isConservative_fibreMap_of_rho (hp.2 s) (hp.2 s₀) hF hFi hF₁.1 n,
      preservesColimitsOfShape_fibreMap_of_rho (hp.2 s) (hp.2 s₀) hF hFi (hK s) (hK s₀) hF₁.2 n⟩

/-- **Geometric realisations generate the tuples over `s` from the free ones**, the targets of
coCartesian edges out of the member at `s₀`. -/
theorem mem_of_free [Quasicategory S] {f : Edge s₀ s}
    (hf : ∀ {K : SSet.{u}} (w : K ⊗ Δ[1] ⟶ S), ι₀ ≫ w = SSet.const s₀ → ι₁ ≫ w = SSet.const s →
      w = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) {n : NFin.{u} _⦋0⦌}
    {G : (fibre p (s, n) : SSet.{u}) ⟶ fibre (familyFibreProj p s₀) n}
    (hG : G ≫ (fibre (familyFibreProj p s₀) n).ι = (fibre p (s, n)).ι ≫ R)
    (hGc : IsConservative G ∧ PreservesColimitsOfShape (NDelta.{u} 1) G)
    (hD : HasColimitsOfShape (NDelta.{u} 1) (fibre p (s, n) : SSet.{u})) (P : Set (X _⦋0⦌))
    (hP : ∀ e : X _⦋1⦌, p.app _ e = (f.edge, NFin.{u}.σ 0 n) → IsCoCartesianEdge p e → X.δ 0 e ∈ P)
    (hPc : ∀ (c : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fibre p (s, n) : SSet.{u})) z, IsColimitCocone c z →
      (∀ k, ((ι₀ ≫ c).app _ k).1 ∈ P) → z.1 ∈ P)
    (y : (fibre p (s, n) : SSet.{u}) _⦋0⦌) : y.1 ∈ P := by
  let q := familyAt p n
  have sq := isPullback_familyAt p n
  have hq : IsCoCartesianFibration q := hp.1.of_isPullback sq
  have := hq.1
  have hs₀ := quasicategory_fibre q s₀
  have hs := quasicategory_fibre q s
  obtain ⟨U, H, h₀, h₁, hH, hHι⟩ := h.exists_at n
  obtain ⟨a, haι, ha⟩ := h.exists_iso_fibre hG h₀ hHι
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq f
  obtain ⟨adj⟩ :=
    nonempty_adjunction_familyAt hp.1.1 hf h₀ h₁ hH hs₀ hs (F := ObjectProperty.homMk F) hF
  have hU := isConservative_and_preserves_of_iso (G' := (fibre q s).ι ≫ U) a.symm
    (fibreFibreIso (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) s₀ n).symm
    (by rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ha]) hGc
  have := adj.forall_mem_of_free hU.1 (hD.of_iso a.symm) hU.2 (P := {x | (a.hom.app _ x).1 ∈ P})
    (fun x => ?_) (fun c z hc hk => hPc (c ≫ a.hom) _ (hc.comp_iso a) hk) (a.inv.app _ y)
  · exact (congrArg (fun φ => (φ.app _ y).1 ∈ P) a.inv_hom_id).mp this
  · obtain ⟨e, -, he, hef, hec⟩ := hF.exists_isCoCartesianEdge x
    have hx : (a.hom.app _ (F.app _ x)).1 = X.δ 0 e.1 :=
      (congrArg (fun φ => φ.app _ (F.app _ x)) haι).trans (congrArg Subtype.val he.symm)
    exact Set.mem_ofPred.2 (hx ▸ hP e.1 (Prod.ext hef (eq_σ_of_mem_fibre e.2))
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp.1 sq e).2 hec))

end IsFibreRestriction

end RefinedNotions
