import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalBundles
import Canon.Lemmas.MainEquivalence.Parabolic.PoleDegree
import Canon.Lemmas.MainEquivalence.Parabolic.SplitModifications
import Canon.Lemmas.MainEquivalence.Reducible.ScalarRepresentations
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Degrees of modifications of parabolic bundles

Let `P → M` be the Levi quotient of a parabolic subgroup of `G`, and `V` a representation of `G`
whose highest part is a line `W`. Let a modification at points, over a domain, of the bundle under
`P` of a bundle `Q` under `M` have poles of order at most `a i` in `V`. It raises the degree of the
line of `W` by at most the sum of the `a i`. If the degree rises by this sum, then it comes from a
modification of `Q`.

## Main results

* `MainEquivalence.HasPolesLE.parabolic_degree_le`: the bound for all bundles under `P`.
* `MainEquivalence.HasPolesLE.degree_le_and_exists_isPush`,
  `MainEquivalence.degree_le_and_exists_isPush`: the bound, and the case of equality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Tori
  SatakeTheory.Parabolic PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

section Characters

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {W : FDComod.{u, u} k H}

/-- The line of a character is the bundle of the representation of rank one. -/
theorem nonempty_characterLine_iso_of_coact {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor (hopfGroup k H) Y) (hW : Module.finrank k W = 1) {g : GroupLike k H}
    (h : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : H)) :
    Nonempty ((characterTorsor (groupLikeHom g) P).characterLine ≅ P.associatedBundle W) := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨a⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong (groupLikeHom g) P
    (FDComod.character k (1 : ℤ))
  obtain ⟨i⟩ := FDComod.nonempty_iso_of_coact (W := W)
    (V := (FDComod.character k (1 : ℤ)).restrict (groupLikeHom g).toCoalgHom)
    (Module.finrank_self k) hW (fun c ↦ congrArg (c ⊗ₜ[k] ·)
      ((groupLikeHom_single g 1).trans (congrArg _ (zpow_one g)))) h
  exact ⟨a ≪≫ (associatedBundleFunctor Y.hom P.proj.left P.schemeAct P.schemeAct_proj).mapIso i⟩

/-- The line of a character of a quotient group is that of the character of the group. -/
theorem nonempty_characterLine_iso_inducedAlong {L : Type u} [CommRing L] [HopfAlgebra k L]
    {r : L →ₐc[k] H}
    [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
    {Y : Over (Spec (CommRingCat.of k))} (P : SchemeTorsor (hopfGroup k H) Y) {g : GroupLike k L}
    {g' : GroupLike k H} (hg : (g' : H) = r g) {W : FDComod.{u, u} k L}
    (hW₁ : Module.finrank k W = 1) (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : L)) :
    Nonempty ((characterTorsor (groupLikeHom g') P).characterLine ≅
      (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P).associatedBundle W) := by
  obtain ⟨a⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong r P W
  obtain ⟨b⟩ := nonempty_characterLine_iso_of_coact (W := W.restrict r.toCoalgHom) P hW₁ (g := g')
    fun w ↦ (congrArg (r.toCoalgHom.toLinearMap.lTensor W) (hW w)).trans
      (congrArg (w ⊗ₜ[k] ·) hg.symm)
  exact ⟨b ≪≫ a.symm⟩

end Characters

section Split

variable {k : Type u} [Field k] [IsAlgClosed k] {H L : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing L] [HopfAlgebra k L] {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]
  {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

/-- The bound for modifications with poles of order at most `a i`, for a torsor that is induced
along a section of `H → L`. -/
theorem HasPolesLE.degree_le_of_split (hir : ∀ a, i (r a) = a) {n : ℕ} {d : Fin n → Fin n → H}
    (hd : FDComod.IsComatrix (k := k) d) {g : GroupLike k L}
    (hg : r g ∈ Submodule.span k (Set.range fun p : Fin n × Fin n ↦ d p.1 p.2))
    {W : FDComod.{u, u} k L} (hW₁ : Module.finrank k W = 1)
    (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (g : L))
    {m : Modification A x (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) Q)} {a : I → ℤ}
    (h : HasPolesLE a d m.off) {q q' : ℤ} (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hm : HasFibreDegree ((inducedAlong (algHomEquivSpec (r : L →ₐ[k] H))
      m.source).associatedBundle W) q') :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i →
      ContainsLattice (fun p q ↦ d p q * r ((g⁻¹ : GroupLike k L) : L)) m.off) := by
  let g' : GroupLike k H := ⟨r g, g.2.map r⟩
  have hr : ∀ w : W.restrict r.toCoalgHom, (W.restrict r.toCoalgHom).coact w = w ⊗ₜ[k] (g' : H) :=
    fun w ↦ congrArg (r.toCoalgHom.toLinearMap.lTensor W) (hW w)
  obtain ⟨a₁⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong r m.source W
  obtain ⟨b₁⟩ := nonempty_characterLine_iso_of_coact m.source hW₁ hr
  obtain ⟨a₂⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong i Q (W.restrict r.toCoalgHom)
  obtain ⟨b₂⟩ := nonempty_characterLine_iso_of_coact
    (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) Q) hW₁ hr
  obtain ⟨c⟩ := FDComod.nonempty_iso_of_coact (V := (W.restrict r.toCoalgHom).restrict i.toCoalgHom)
    (W := W) hW₁ hW₁ (fun w ↦ (congrArg (i.toCoalgHom.toLinearMap.lTensor W) (hr w)).trans
      (congrArg (w ⊗ₜ[k] ·) (hir _))) hW
  have h₁ : ((g'⁻¹ : GroupLike k H) : H) = r ((g⁻¹ : GroupLike k L) : L) :=
    left_inv_eq_right_inv (g.2.map r).antipode_mul_cancel
      ((map_mul r _ _).symm.trans ((congrArg r g.2.mul_antipode_cancel).trans (map_one r)))
  rw [← h₁]
  exact h.degree_le hd hg (hQ.of_iso (b₂ ≪≫ a₂ ≪≫ (associatedBundleFunctor _ Q.proj.left Q.schemeAct
    Q.schemeAct_proj).mapIso c).symm) (hm.of_iso (b₁ ≪≫ a₁.symm).symm)

end Split

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ)
  (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]
  {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (leviGroup (innerAction B.torus) l) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction B.torus) l)} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v))

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hξ in
/-- The character of the highest line is a coefficient of the restriction to the attractor. -/
theorem leviHom_mem_span {n : ℕ} (hv : FDComod.weightSpace B.torus V χ = k ∙ v)
    (e : Module.Basis (Fin n) k V) :
    leviHom (innerAction B.torus) l (Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) ∈
      Submodule.span k (Set.range fun p : Fin n × Fin n ↦ Ideal.Quotient.mk
        (attractorIdeal (innerAction B.torus) l) (FDComod.coeff V e p.1 p.2)) := by
  let T := innerAction B.torus
  let z := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)
  have h := Submodule.mem_map_of_mem (f := (z : H →ₐ[k] H ⧸ attractorIdeal T l).toLinearMap)
    (FDComod.coeffSpan_eq_span_of_basis V e _ (FDComod.coact_basis V e) ▸
      FDComod.coeffMap_mem_coeffSpan V ξ v)
  rw [Submodule.map_span, ← Set.range_comp] at h
  have hg : leviHom T l (Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) =
    Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v) := leviHom_highestCoefficient hv hξ
  exact hg ▸ h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hv hξv hξ hlt hW₁ hW in
/-- **Modifications with poles of order at most `a i`** of a bundle for a parabolic subgroup raise
the degree of the highest line by at most the sum of the `a i`. -/
theorem HasPolesLE.parabolic_degree_le {n : ℕ} (e : Module.Basis (Fin n) k V) {A : Type u}
    [CommRing A] [IsDomain A] [Algebra k A] {f : R →ₐ[k] A}
    {P : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {N : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N} {a : I → ℤ}
    (h : HasPolesLE a (fun p q ↦ Ideal.Quotient.mk (attractorIdeal (innerAction B.torus) l)
      (FDComod.coeff V e p q)) off) {q q' : ℤ}
    (hP : HasFibreDegree ((inducedAlong (parabolicToLevi (innerAction B.torus) l)
      P).associatedBundle W) q)
    (hN : HasFibreDegree ((inducedAlong (parabolicToLevi (innerAction B.torus) l)
      N).associatedBundle W) q') : q' ≤ q + ∑ i, a i := by
  let T := innerAction B.torus
  let z := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)
  let g : GroupLike k (H ⧸ fixedIdeal T l) :=
    ⟨_, isGroupLikeElem_highestCoefficient (φ := B.torus) hv hξv hξ hlt⟩
  let g' : GroupLike k (H ⧸ attractorIdeal T l) := ⟨leviHom T l g, g.2.map (leviHom T l)⟩
  obtain ⟨i⟩ := nonempty_characterLine_iso_inducedAlong (r := leviHom T l) (g := g) (g' := g') P rfl
    hW₁ hW
  obtain ⟨i'⟩ := nonempty_characterLine_iso_inducedAlong (r := leviHom T l) (g := g) (g' := g') N
    rfl hW₁ hW
  exact (h.degree_le (g := g') ((FDComod.isComatrix_coeff V e).map (i := z))
    (leviHom_mem_span B hξ hv e) (hP.of_iso i.symm) (hN.of_iso i'.symm)).1

include hH hl hχ hv hξv hξ hlt hW₁ hW

/-- **Modifications with poles of order at most `a i`** of a parabolic bundle that comes from the
Levi subgroup raise the degree of the highest line by at most the sum of the `a i`, and those that
raise it by this sum come from the Levi subgroup. -/
theorem HasPolesLE.degree_le_and_exists_isPush {n : ℕ} (e : Module.Basis (Fin n) k V) {A : Type u}
    [CommRing A] [IsDomain A] [Algebra k A]
    {m : Modification A x (inducedAlong (leviToParabolic (innerAction B.torus) l) Q)} {a : I → ℤ}
    (h : HasPolesLE a (fun p q ↦ Ideal.Quotient.mk (attractorIdeal (innerAction B.torus) l)
      (FDComod.coeff V e p q)) m.off) {q q' : ℤ}
    (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hm : HasFibreDegree ((inducedAlong (parabolicToLevi (innerAction B.torus) l)
      m.source).associatedBundle W) q') :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i → ∃ m' : Modification A x Q,
      ContainsLattice (leviMatrix B.torus l e ξ v) m'.off ∧ m.IsPush (AlgHom.id k A)
        (inducedModification (leviToParabolic (innerAction B.torus) l) m')) := by
  let T := innerAction B.torus
  let z := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)
  let g : GroupLike k (H ⧸ fixedIdeal T l) :=
    ⟨_, isGroupLikeElem_highestCoefficient (φ := B.torus) hv hξv hξ hlt⟩
  obtain ⟨hle, heq⟩ := h.degree_le_of_split (g := g) (inclusionHom_leviHom T l)
    ((FDComod.isComatrix_coeff V e).map (i := z)) (leviHom_mem_span B hξ hv e) hW₁ hW hQ hm
  refine ⟨hle, fun hq ↦ ?_⟩
  obtain ⟨hL, hb⟩ := isLeviModification_parabolic hH B hl hχ hv hξv hξ hlt e (heq hq)
  have : Algebra.FinitePresentation k (H ⧸ attractorIdeal T l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal T l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact hL.exists_isPush_inducedModification (inclusionHom_leviHom T l)
    (keepsIntegralPoints_leviMatrix hH B hl hχ hv hξv hξ hlt e)
    (isComatrix_leviMatrix hv hξv hξ hlt e) hb

/-- The same for the poles of the induced modification. -/
theorem degree_le_and_exists_isPush {n : ℕ} (e : Module.Basis (Fin n) k V) {A : Type u} [CommRing A]
    [IsDomain A] [Algebra k A]
    {m : Modification A x (inducedAlong (leviToParabolic (innerAction B.torus) l) Q)} {a : I → ℤ}
    (h : HasPolesLE a (FDComod.coeff V e)
      (inducedModification (parabolicInclusion (innerAction B.torus) l) m).off) {q q' : ℤ}
    (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hm : HasFibreDegree ((inducedAlong (parabolicToLevi (innerAction B.torus) l)
      m.source).associatedBundle W) q') :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i → ∃ m' : Modification A x Q,
      ContainsLattice (leviMatrix B.torus l e ξ v) m'.off ∧ m.IsPush (AlgHom.id k A)
        (inducedModification (leviToParabolic (innerAction B.torus) l) m')) :=
  HasPolesLE.degree_le_and_exists_isPush hH B hl hχ hv hξv hξ hlt hW₁ hW e
    (h.of_inducedOff (r := Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) (FDComod.isComatrix_coeff V e)) hQ hm

end MainEquivalence
