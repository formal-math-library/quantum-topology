import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.Parabolic.InducedTwice
import Canon.Lemmas.MainEquivalence.Parabolic.PoleOrder

/-!
# Modifications of torsors with a reduction to the Levi subgroup

Let `P → M` be a map of affine groups with a section. Modifications that are induced along the
section come from `M` near the graphs. Conversely, let a torsor under `P` be induced from one under
`M`. A modification that comes from `M` near the graphs, and is bounded, is induced from a
modification of the torsor under `M`.

## Main results

* `MainEquivalence.isLeviModification_inducedOff`: modifications induced along the section.
* `MainEquivalence.IsLeviModification.exists_isPush_inducedModification`: the converse.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard

namespace MainEquivalence

attribute [local instance] HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H L : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing L] [HopfAlgebra k L] {i : H →ₐc[k] L} {r : L →ₐc[k] H}

theorem algHomEquivSpec_comp_eq_id (hir : ∀ a, i (r a) = a) :
    algHomEquivSpec (i : H →ₐ[k] L) ≫ algHomEquivSpec (r : L →ₐ[k] H) = 𝟙 _ := by
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
  exact congrArg algHomEquivSpec (AlgHom.ext hir)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {f : R →ₐ[k] A}
  {N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

/-- Maps of torsors along a map of groups on the disc and on the punctured disc agree. -/
theorem comp_discToPunctured {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (w : TorsorMapAlong i Q T)
    {σ : HomAlong i (AlgHom.id k _) (discTorsor x T f) (discTorsor x Q f)}
    (hσ : algHomEquivSpec σ.toAlgHom ≫ (discRestriction x T f).point =
      (discRestriction x Q f).point ≫ w.hom)
    {τ : HomAlong i (AlgHom.id k _) (puncturedTorsor x T f) (puncturedTorsor x Q f)}
    (hτ : algHomEquivSpec τ.toAlgHom ≫ (puncturedRestriction x T f).point =
      (puncturedRestriction x Q f).point ≫ w.hom) :
    τ.toAlgHom.comp (discToPunctured x T f).toAlgHom =
      (discToPunctured x Q f).toAlgHom.comp σ.toAlgHom := by
  refine (discRestriction x T f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      discToPunctured_point, hτ, hσ, ← Category.assoc, discToPunctured_point]
  · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]

variable [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- The reduction of an induced torsor to the torsor under `M`. -/
def inducedReduction (hir : ∀ a, i (r a) = a) {Y : Over (Spec (CommRingCat.of k))}
    (N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y) :
    TorsorMapAlong i (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H))
      (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) N))
      (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) N) where
  hom := (inducedTwiceIso (algHomEquivSpec_comp_eq_id hir) N).inv.hom ≫ toInducedAlong _ N
  hom_proj := by rw [Category.assoc, toInducedAlong_proj, SchemeTorsor.Hom.hom_proj]
  act_hom := by
    rw [reassoc_of% (SchemeTorsor.Hom.act_hom _), act_toInducedAlong, comp_lift_assoc]
    simp

/-- **Modifications induced along the section `M → P` are Levi modifications.** -/
theorem isLeviModification_inducedOff (hir : ∀ a, i (r a) = a)
    (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N) :
    IsLeviModification i r (inducedOff (algHomEquivSpec (i : H →ₐ[k] L)) off) := by
  let ι := algHomEquivSpec (i : H →ₐ[k] L)
  let ρ := algHomEquivSpec (r : L →ₐ[k] H)
  let T := inducedAlong ι Q
  let o := inducedOff ι off
  obtain ⟨e⟩ := exists_affineRestriction (inducedAlong ι N) (discι (paramTuple x f))
  obtain ⟨v⟩ :=
    exists_affineRestriction (inducedAlong ρ (inducedAlong ι N)) (discι (paramTuple x f))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel o e
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff ρ o) v
  obtain ⟨σ, hσ⟩ := exists_homAlong_point (inducedReduction hir Q) (discRestriction x T f)
    (discRestriction x (inducedAlong ρ T) f)
  obtain ⟨τ, hτ⟩ := exists_homAlong_point (inducedReduction hir Q) (puncturedRestriction x T f)
    (puncturedRestriction x (inducedAlong ρ T) f)
  obtain ⟨σ', hσ'⟩ := exists_homAlong_point (inducedReduction hir N) e v
  refine ⟨e, v, φ, ψ, hφ, hψ, σ, σ', ?_, ?_⟩
  · refine (discRestriction x _ f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
    · rw [algHomEquivSpec_comp, Category.assoc, discAlong_point, reassoc_of% hσ, algHomEquivSpec_id,
        Category.id_comp]
      refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
      exact (Category.assoc _ _ _).trans (inducedTwiceIso_inv_comp _ _)
    · simp [HomAlong.map_algebraMap]
  · refine (HomAlong.map_eq (τ := τ) ?_).trans (HomAlong.map_eq (τ := τ) ?_).symm
    · refine e.point_ext ?_ (AlgHom.ext fun s ↦ ?_)
      · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hφ, hσ',
          ← Category.assoc (algHomEquivSpec ψ.toAlgHom), hψ, ← Category.assoc]
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine (comp_inducedOff_comp_reduction off (algHomEquivSpec_comp_eq_id hir) ?_ ?_).symm
        · rw [Category.assoc, complementPoint_fst, hτ, ← Category.assoc, complementPoint_fst]
          rfl
        · rw [Category.assoc, complementPoint_proj, complementPoint_proj,
            ← algHomEquivSpec_comp_assoc]
          exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun s ↦ τ.map_algebraMap s)
      · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]
    · exact comp_discToPunctured (inducedReduction hir Q) hσ hτ

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- **A bounded Levi modification of a torsor that is induced from `M` is induced from one of the
torsor under `M`.** -/
theorem IsLeviModification.exists_isPush_inducedModification (hir : ∀ a, i (r a) = a) {n : ℕ}
    {d : Fin n → Fin n → L} (hd : KeepsIntegralPoints i r d) (hc : FDComod.IsComatrix (k := k) d)
    {m : Modification A x (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) Q)}
    (h : IsLeviModification i r m.off)
    (hb : ContainsLattice d (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) m.off)) :
    ∃ m' : Modification A x Q, ContainsLattice d m'.off ∧ m.IsPush (AlgHom.id k A)
      (inducedModification (algHomEquivSpec (i : H →ₐ[k] L)) m') := by
  let m' := leviPart (algHomEquivSpec_comp_eq_id hir) m
  have hp := isPush_leviPart (algHomEquivSpec_comp_eq_id hir) m
  have h₀ : Modification.IsPush (AlgHom.id k A)
      (inducedModification (algHomEquivSpec (i : H →ₐ[k] L)) m') m :=
    (isLeviModification_inducedOff hir m'.off).isPush r hd hc h hb hp
  refine ⟨m', ?_, h₀.symm⟩
  have hb' : ContainsLattice d (inducedModification (algHomEquivSpec (r : L →ₐ[k] H)) m).off := hb
  have hp' := hp.symm
  have h₁ : ContainsLattice d (inducedModification (algHomEquivSpec (r : L →ₐ[k] H))
      (inducedModification (algHomEquivSpec (i : H →ₐ[k] L)) m')).off := hb'.of_isPush hc hp'
  have h₂ := ((hasPolesLE_zero_iff.2 h₁).of_inducedOff hc).of_inducedOff
    (FDComod.IsComatrix.map (i := r) hc)
  simp only [hir] at h₂
  exact hasPolesLE_zero_iff.1 h₂

end MainEquivalence
