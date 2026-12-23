import Canon.Lemmas.MainEquivalence.Isogeny.IrreducibleLifts
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps
import Canon.Lemmas.MainEquivalence.Iwasawa.FieldDecomposition
import Canon.Lemmas.MainEquivalence.Parabolic.FibreModifications
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedModifications

/-!
# Modifications of bundles with a reduction to a parabolic subgroup

Let `P` be a parabolic subgroup of a reductive group `G`. If a bundle has a reduction to `P`, so do
the sources of its modifications over algebraically closed fields. The reductions agree off the
points and are modifications with the same poles.

## Main results

* `MainEquivalence.exists_along_attractor`: reductions to a Levi subgroup give ones to `P`.
* `MainEquivalence.exists_parabolic_modification`: the reduction of the source.
* `MainEquivalence.exists_parabolic_step`, `MainEquivalence.exists_parabolic_fibreStep`: if a torsor
  off finitely many points maps to the reduction of the target, it maps to that of the source.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Tori
  SatakeTheory.Parabolic PositiveGradedBialgebra
open AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

section Source

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {I J : Type u} [Fintype I] [Fintype J] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {y : J → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}

/-- A torsor off finitely many points that maps to the target of a modification maps to its source,
if the complement of the points lies in that of the modification. -/
theorem exists_mapOver_source {S : SchemeTorsor G (graphsComplement y)}
    {T : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {V : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (o : MapOver (graphsComplementι (paramTuple x f)) (T.pullback (offToBase x f)) V)
    (σ : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec f) S T)
    {κ : graphsComplement y ⟶ graphsComplement (paramTuple x f)}
    (hκ : κ ≫ graphsComplementι _ = graphsComplementι y) :
    ∃ (b : S.tot ⟶ (T.pullback (offToBase x f)).tot) (σ' : MapOver (graphsComplementι y) S V),
      b ≫ T.pullbackFst _ = σ.hom ∧ b ≫ (T.pullback _).proj = S.proj ≫ κ ∧
        σ'.hom = b ≫ o.hom := by
  let c := (MapOver.ofPullback T (offToBase x f)).lift σ κ (by rw [offToBase, reassoc_of% hκ])
  exact ⟨c.hom, c.compOver o hκ, MapOver.lift_hom_fst _ _ _ _, c.isPullback.w, rfl⟩

/-- A map of complements from one of a torsor. -/
theorem exists_graphsComplement_hom {z : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
    (S : SchemeTorsor G (graphsComplement y)) {t : S.tot ⟶ graphsComplement z}
    (ht : t ≫ graphsComplementι z = S.proj ≫ graphsComplementι y) :
    ∃ κ : graphsComplement y ⟶ graphsComplement z,
      κ ≫ graphsComplementι z = graphsComplementι y := by
  have h : Set.range (graphsComplementι y).left ⊆ Set.range (graphsComplementι z).left := by
    rintro _ ⟨a, rfl⟩
    have := S.surjective
    obtain ⟨b, rfl⟩ := S.proj.left.surjective a
    exact ⟨t.left b, DFunLike.congr_fun (congrArg (fun f ↦ f.left.base.hom) ht) b⟩
  refine ⟨Over.homMk (IsOpenImmersion.lift (graphsComplementι z).left (graphsComplementι y).left h)
    ?_, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w (graphsComplementι z), IsOpenImmersion.lift_fac_assoc, Over.w]

end Source

section Reductions

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] {l : Λ →+ ℤ} {T : CharacterAction k H Λ}
  {Y : Over (Spec (CommRingCat.of k))}

/-- A reduction to the fixed points gives one to the attractor. -/
theorem exists_along_attractor {Q : SchemeTorsor (leviGroup T l) Y}
    {P : SchemeTorsor (hopfGroup k H) Y}
    (u : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) Q P) :
    ∃ j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l))
      (inducedAlong (leviToParabolic T l) Q) P, toInducedAlong _ Q ≫ j.hom = u.hom := by
  let i := inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)
  let r := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)
  let E := inducedAlong (leviToParabolic T l) Q
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  let v : TorsorMapAlong i Q E :=
    ⟨toInducedAlong _ Q, toInducedAlong_proj _ Q, act_toInducedAlong _ Q⟩
  let w : TorsorMapAlong r E (inducedAlong (parabolicInclusion T l) E) :=
    ⟨toInducedAlong _ E, toInducedAlong_proj _ E, act_toInducedAlong _ E⟩
  let u' : TorsorMapAlong (i.comp r) Q P := ⟨u.hom, u.hom_proj, u.act_hom⟩
  let m := mapAlong (v.comp w) u' (MapOver.idMap Q rfl)
  refine ⟨⟨w.hom ≫ m.hom, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, m.isPullback.w, Category.comp_id, w.hom_proj]
  · rw [reassoc_of% w.act_hom, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  · exact (Category.assoc _ _ _).symm.trans ((hom_mapAlong (v.comp w) u' _).trans
      (Category.id_comp _))

end Reductions

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} (hH : IsReductive k H)
  (B : BorelTorus k H Λ) (hl : B.IsDominant l)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {I R : Type u} [Fintype I] [CommRing R]
  [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}

include hH hl in
/-- **Modifications over a field of a bundle with a reduction to the parabolic subgroup.** -/
theorem exists_parabolic_modification
    {E : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    (j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) E P) (N : Modification K x P) :
    ∃ (V : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
        (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple x N.map)) (E.pullback (offToBase x N.map)) V)
      (j' : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction B.torus) l)) V N.source),
      (∀ {n : ℕ} {c : Fin n → Fin n → H} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c N.off → HasPolesLE a (fun p q ↦ Ideal.Quotient.mk _ (c p q)) o) ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ (E.pullback (offToBase x N.map)).tot}
        {q : U ⟶ (P.pullback (offToBase x N.map)).tot},
        q ≫ P.pullbackFst _ = p ≫ E.pullbackFst _ ≫ j.hom →
          q ≫ (P.pullback _).proj = p ≫ (E.pullback _).proj →
            q ≫ N.off.hom = p ≫ o.hom ≫ j'.hom := by
  let r := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction B.torus) l)
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (H ⧸ attractorIdeal (innerAction B.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨v₀⟩ := exists_affineRestriction N.source (discι (paramTuple x N.map))
  obtain ⟨s, hs⟩ := exists_section_discRing v₀.torsor
  obtain ⟨t, ht⟩ := exists_section_discRing (discTorsor x E N.map)
  obtain ⟨t', ⟨-, ht'⟩, -⟩ := (discToPunctured x E N.map).existsUnique_algHom
    ((IsScalarTower.toAlgHom k (discRing (paramTuple x N.map)) _).comp t) (AlgHom.id k _)
    fun b ↦ congrArg _ (ht b)
  obtain ⟨V, o, j', h⟩ := exists_reduction_modification r
    (fun g ↦ exists_arc_mul_attractor_of_field hH B hl g) j N.off hs (DFunLike.congr_fun ht')
  exact ⟨V, o, j', fun {_ _} hc {_} ha ↦ ha.of_torsorMapAlong j j' h hc, h⟩

include hH hl in
/-- The same with a torsor off finitely many points that maps to the reduction. -/
theorem exists_parabolic_step {E : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    (j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) E P) (N : Modification K x P)
    {J : Type u} [Fintype J] {y : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
    {S : SchemeTorsor (parabolicGroup (innerAction B.torus) l) (graphsComplement y)}
    (σ : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec N.map) S E)
    {U : Over (Spec (CommRingCat.of k))} {t : U ⟶ S.tot}
    {q : U ⟶ (P.pullback (offToBase x N.map)).tot} (hq : q ≫ P.pullbackFst _ = t ≫ σ.hom ≫ j.hom)
    (hq' : q ≫ (P.pullback _).proj ≫ graphsComplementι _ = t ≫ S.proj ≫ graphsComplementι y)
    {κ : graphsComplement y ⟶ graphsComplement (paramTuple x N.map)}
    (hκ : κ ≫ graphsComplementι _ = graphsComplementι y) :
    ∃ (V : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
        (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple x N.map)) (E.pullback (offToBase x N.map)) V)
      (j' : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction B.torus) l)) V N.source)
      (σ' : MapOver (graphsComplementι y) S V),
      (∀ {n : ℕ} {c : Fin n → Fin n → H} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c N.off → HasPolesLE a (fun p q ↦ Ideal.Quotient.mk _ (c p q)) o) ∧
      (∀ {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ (E.pullback (offToBase x N.map)).tot}
        {q : U ⟶ (P.pullback (offToBase x N.map)).tot},
        q ≫ P.pullbackFst _ = p ≫ E.pullbackFst _ ≫ j.hom →
          q ≫ (P.pullback _).proj = p ≫ (E.pullback _).proj →
            q ≫ N.off.hom = p ≫ o.hom ≫ j'.hom) ∧
      q ≫ N.off.hom = t ≫ σ'.hom ≫ j'.hom := by
  obtain ⟨V, o, j', h, h'⟩ := exists_parabolic_modification hH B hl j N
  obtain ⟨b, σ', hb, hb', hσ'⟩ := exists_mapOver_source o σ hκ
  refine ⟨V, o, j', σ', h, h', ?_⟩
  rw [hσ', h' (p := t ≫ b) (q := q) ?_ (graphsComplement.hom_ext ?_)]
  · simp only [Category.assoc]
  · rw [hq, Category.assoc, reassoc_of% hb]
  · rw [Category.assoc, hq', Category.assoc, Category.assoc, reassoc_of% hb', hκ]

include hH hl in
/-- The same for a family with the target of the reduction as a fibre. -/
theorem exists_parabolic_fibreStep {E : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    (j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) E N)
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {M : Modification K x P} (θ : MapOver (X ◁ algHomEquivSpec M.map) N P)
    {J : Type u} [Fintype J] {y : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
    {S : SchemeTorsor (parabolicGroup (innerAction B.torus) l) (graphsComplement y)}
    (σ : MapOver (graphsComplementι y) S E)
    {U : Over (Spec (CommRingCat.of k))} {t : U ⟶ S.tot}
    {q : U ⟶ (P.pullback (offToBase x M.map)).tot}
    (hq : q ≫ P.pullbackFst _ = t ≫ σ.hom ≫ j.hom ≫ θ.hom)
    (hq' : q ≫ (P.pullback _).proj ≫ graphsComplementι _ = t ≫ S.proj ≫ graphsComplementι y)
    {κ : graphsComplement y ⟶ graphsComplement (paramTuple x M.map)}
    (hκ : κ ≫ graphsComplementι _ = graphsComplementι y) :
    ∃ (V : SchemeTorsor (parabolicGroup (innerAction B.torus) l)
        (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple (paramTuple x M.map) (AlgHom.id k K)))
        (E.pullback (offToBase (paramTuple x M.map) (AlgHom.id k K))) V)
      (j' : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction B.torus) l)) V M.source)
      (σ' : MapOver (graphsComplementι y) S V),
      (∀ {n : ℕ} {c : Fin n → Fin n → H} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c M.off → HasPolesLE a (fun p q ↦ Ideal.Quotient.mk _ (c p q)) o) ∧
      q ≫ M.off.hom = t ≫ σ'.hom ≫ j'.hom := by
  have hid := Modification.whiskerLeft_algHomEquivSpec_id (X := X) (A := K)
  have hz : paramTuple (paramTuple x M.map) (AlgHom.id k K) = paramTuple x M.map :=
    funext fun i ↦ (congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : graphsComplement y ⟶ graphsComplement (paramTuple (paramTuple x M.map)
      (AlgHom.id k K)), κ' ≫ graphsComplementι _ = graphsComplementι y := by
    rw [hz]
    exact ⟨κ, hκ⟩
  obtain ⟨off, hoff, hoff'⟩ := exists_fibreModification M θ
  obtain ⟨q', h₁, h₂⟩ : ∃ q' : U ⟶ (N.pullback (offToBase (paramTuple x M.map)
      (AlgHom.id k K))).tot, q' ≫ N.pullbackFst _ = t ≫ σ.hom ≫ j.hom ∧
        q' ≫ (N.pullback _).proj = t ≫ S.proj ≫ κ' :=
    (N.isPullback_pullbackFst _).exists_lift _ _ (by
      rw [Category.assoc, Category.assoc, j.hom_proj, σ.isPullback.w, offToBase, hid,
        Category.comp_id, Category.assoc, Category.assoc, hκ'])
  obtain ⟨V, o, j', σ', h, -, h'⟩ := exists_parabolic_step hH B hl j
    ⟨AlgHom.id k K, M.source, off⟩ (σ.compOver (MapOver.idMap E hid) rfl) (t := t) (q := q')
    (h₁.trans (congrArg (fun z ↦ t ≫ z ≫ j.hom) (Category.comp_id _).symm)) (by
      rw [reassoc_of% h₂, hκ']) hκ'
  refine ⟨V, o, j', σ', fun {_ _} hc {_} ha ↦ h hc (hoff hc ha), ?_⟩
  rw [hoff' (p := q') (q := q) ?_ ?_]
  · exact h'
  · rw [hq, reassoc_of% h₁]
  · rw [hq', reassoc_of% h₂, hκ']

end MainEquivalence
