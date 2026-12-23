import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.Kernels.ParabolicSources
import Canon.Lemmas.MainEquivalence.Parabolic.SourceDegree

/-!
# Borel degrees of the sources of a family of modifications

Modifications of a torsor with a reduction to a Borel subgroup, over a domain of finite type. After
an injective extension of the domain, their sources have a reduction to the Borel subgroup with a
degree. If the modifications have poles of order at most `N i` on a representation, this degree is
larger than that of the torsor by at most `∑ i, N i` on the weights of the representation.

## Main results

* `MainEquivalence.exists_reduction_of_isPush`: modifications of a torsor with a reduction have a
  reduction, if those of the induced torsor come from modifications of the reduction.
* `MainEquivalence.exists_hasFibreDegree_character_of_isDomain`: the degrees of a torsor of a torus
  over a domain are a homomorphism.
* `MainEquivalence.exists_isPush_inducedModification_borel`: modifications of a bundle induced from
  a Borel subgroup come from this subgroup, over a larger domain.
* `MainEquivalence.HasBorelDegree.exists_push_source`: the degrees of the sources.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
  LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement SatakeTheory.Parabolic
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open SatakeTheory.Tori (lineClassAlong lineClassAlong_mul)

namespace MainEquivalence

section Reduction

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A]
  [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {G M : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj M]

/-- Restrictions to the complements of the graphs are natural in the torsor. -/
theorem offMap_comp_restrict {B : Type u} [CommRing B] [Algebra k B]
    {E Q : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (θ : MapOver (𝟙 _) E Q)
    {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f') :
    (offMap x E hg).hom ≫ (θ.restrict (j := offToBase x f) (j' := offToBase x f) (𝟙 _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).hom =
      (θ.restrict (j := offToBase x f') (j' := offToBase x f') (𝟙 _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).hom ≫ (offMap x Q hg).hom := by
  refine (Q.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
  · rw [Category.assoc, MapOver.restrict_hom_fst, offMap_hom_fst_assoc, Category.assoc,
      offMap_hom_fst, MapOver.restrict_hom_fst]
  · rw [Category.assoc, MapOver.restrict_hom_proj, Category.comp_id, (offMap x E hg).isPullback.w,
      Category.assoc, (offMap x Q hg).isPullback.w, MapOver.restrict_hom_proj_assoc,
      Category.id_comp]

variable (π : G ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom]
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor M (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- **Modifications of a torsor with a reduction** have a reduction, if those of the induced torsor
come from modifications of the reduction. -/
theorem exists_reduction_of_isPush {j : P.tot ⟶ Q.tot} (hj : j ≫ Q.proj = P.proj)
    (hj' : P.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ π) ≫ Q.act) (m : Modification A x Q) :
    ∃ c : MapOver (graphsComplementι (paramTuple x m.map))
        ((inducedAlong π P).pullback (offToBase x m.map)) m.source,
      ∀ {B : Type u} [CommRing B] [Algebra k B] {f : A →ₐ[k] B} {f' : R →ₐ[k] B}
        {N : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
        {o : MapOver (graphsComplementι (paramTuple x f')) (P.pullback (offToBase x f')) N}
        {V : SchemeTorsor M (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
        {off : MapOver (graphsComplementι (paramTuple x f')) (Q.pullback (offToBase x f')) V},
        Modification.IsPush f ⟨m.map, m.source, c⟩ ⟨f', _, inducedOff π o⟩ →
          m.IsPush f ⟨f', V, off⟩ → ∃ i : N.tot ⟶ V.tot, i ≫ V.proj = N.proj ∧
            N.act ≫ i = lift (fst _ _ ≫ i) (snd _ _ ≫ π) ≫ V.act ∧
            ∀ {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (P.pullback (offToBase x f')).tot}
              {q : T ⟶ (Q.pullback (offToBase x f')).tot},
              q ≫ Q.pullbackFst _ = p ≫ P.pullbackFst _ ≫ j →
                q ≫ (Q.pullback _).proj = p ≫ (P.pullback _).proj →
                  q ≫ off.hom = p ≫ o.hom ≫ i := by
  obtain ⟨θ, hθ⟩ := SatakeTheory.Tori.exists_mapOver_of_equivariant π rfl j hj hj'
  refine ⟨(θ.restrict (j := offToBase x m.map) (j' := offToBase x m.map) (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)).compOver m.off (Category.id_comp _), ?_⟩
  rintro B _ _ f f' N o V off ⟨_, w', hw'⟩ ⟨h₀, v', hv'⟩
  have hf : f.comp m.map = f' := h₀
  obtain ⟨v, hv⟩ : ∃ v : MapOver (X ◁ algHomEquivSpec f) V m.source,
      off.hom ≫ v.hom = (offMap x Q hf).hom ≫ m.off.hom := ⟨v', hv'⟩
  obtain ⟨w, hw⟩ : ∃ w : MapOver (X ◁ algHomEquivSpec f) (inducedAlong π N) m.source,
      (inducedOff π o).hom ≫ w.hom = (offMap x (inducedAlong π P) hf).hom ≫
        (θ.restrict (j := offToBase x m.map) (j' := offToBase x m.map) (𝟙 _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)).hom ≫ m.off.hom := ⟨w', hw'⟩
  rw [reassoc_of% offMap_comp_restrict (x := x) θ hf] at hw
  have hl := MapOver.lift_hom_fst v w (𝟙 _) (Category.id_comp _)
  let l := v.lift w (𝟙 _) (Category.id_comp _)
  have hl' : (toInducedAlong π N ≫ l.hom) ≫ V.proj = N.proj := by
    rw [Category.assoc, l.isPullback.w, Category.comp_id, toInducedAlong_proj]
  refine ⟨toInducedAlong π N ≫ l.hom, hl', ?_, fun {T p q} h h' ↦ ?_⟩
  · rw [reassoc_of% act_toInducedAlong π N, l.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc]
  · let q' : T ⟶ ((inducedAlong π P).pullback (offToBase x f')).tot :=
      ((inducedAlong π P).isPullback_pullbackFst (offToBase x f')).lift
        (p ≫ P.pullbackFst _ ≫ toInducedAlong π P) (p ≫ (P.pullback _).proj) (by
          rw [Category.assoc, Category.assoc, toInducedAlong_proj, Category.assoc,
            (P.isPullback_pullbackFst (offToBase x f')).w])
    have h₁ : q' ≫ (inducedAlong π P).pullbackFst _ = _ := IsPullback.lift_fst _ _ _ _
    have h₂ : q' ≫ ((inducedAlong π P).pullback _).proj = _ := IsPullback.lift_snd _ _ _ _
    have h₃ : q' ≫ (θ.restrict (j := offToBase x f') (j' := offToBase x f') (𝟙 _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).hom = q :=
      (Q.isPullback_pullbackFst (offToBase x f')).hom_ext
        (by rw [Category.assoc, MapOver.restrict_hom_fst, reassoc_of% h₁, hθ, h])
        (by rw [Category.assoc, MapOver.restrict_hom_proj, Category.comp_id, h₂, h'])
    have h₄ : q' ≫ (inducedOff π o).hom = p ≫ o.hom ≫ toInducedAlong π N :=
      comp_inducedOff π o h₁ h₂
    refine v.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hv, ← h₃, Category.assoc, ← hw, reassoc_of% h₄,
        Category.assoc, Category.assoc, Category.assoc, hl]
    · rw [Category.assoc, off.isPullback.w, reassoc_of% h', Category.assoc, Category.assoc, hl',
        o.isPullback.w]

end Reduction

section Degrees

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]

/-- A line on a family of curves over a domain has a degree. -/
theorem exists_hasFibreDegree_of_isDomain {L : (X ⊗ Picard.specOver k R).left.Modules}
    (hL : L.IsInvertible) : ∃ d, HasFibreDegree L d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨n, e, d, he, h⟩ := C.exists_degree_idempotents (R := R) ⟨L, hL⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.complete.trans_ne one_ne_zero)
  have h₁ := h i R (.id k R) ((IsIdempotentElem.iff_eq_zero_or_one.1 (he.idem i)).resolve_left hi)
  have h₂ : IsDegreeClass (Scheme.LineClass.along (X ◁ Picard.specOverMap (.id k R))
    (Scheme.LineClass.mk L hL)) (d i) := ⟨_, hL.pullback _, rfl, h₁⟩
  rw [Picard.specOverMap_id, MonoidalCategory.whiskerLeft_id] at h₂
  exact ⟨d i, h₂.hasFibreDegree (Scheme.LineClass.pullback_id _).symm⟩

/-- **The degrees of a torsor of a torus** on a family of curves over a domain are a
homomorphism. -/
theorem exists_hasFibreDegree_character_of_isDomain {Λ : Type u} [AddCommGroup Λ]
    (F : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Picard.specOver k R)) :
    ∃ d : Λ →+ ℤ, ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ) := by
  have h (χ : Λ) : ∃ e, IsDegreeClass (lineClassAlong (characterMap k χ) F) e :=
    (exists_hasFibreDegree_of_isDomain
      (inducedAlong (characterMap k χ) F).isInvertible_characterLine).imp fun _ h ↦ ⟨_, _, rfl, h⟩
  choose e he using h
  refine ⟨AddMonoidHom.mk' e fun χ χ' ↦ ?_, fun χ ↦ ?_⟩
  · have h := (he χ).mul (he χ')
    rw [← lineClassAlong_mul (characterMap_mul χ χ')] at h
    exact HasFibreDegree.eq (inducedAlong (characterMap k (χ + χ')) F).isInvertible_characterLine
      (⊥ : PrimeSpectrum R) ((he _).hasFibreDegree rfl) (h.hasFibreDegree rfl)
  · obtain ⟨i⟩ := nonempty_characterLine_iso F χ
    exact ((he χ).hasFibreDegree rfl).of_iso i

end Degrees

section Borel

variable {k L Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing L]
  [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {I : Type u} [Fintype I] {R : Type u} [CommRing R]
  [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} (hL : IsReductive k L)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

include hL

/-- **Modifications of a bundle induced from a Borel subgroup** come from modifications of the
bundle under this subgroup, over a larger domain. -/
theorem exists_isPush_inducedModification_borel (P : BorelTorus k L Λ)
    {T : SchemeTorsor P.borelGroup (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {D : Type u}
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    (g : Modification D x (inducedAlong (algHomEquivSpec
      (Bialgebra.Quotient.mkBialgHom (R := k) P.borel : L →ₐ[k] L ⧸ P.borel)) T)) :
    ∃ (D' : Type u) (_ : CommRing D') (_ : IsDomain D') (_ : Algebra k D')
      (_ : Algebra.FiniteType k D') (f : D →ₐ[k] D') (_ : Function.Injective f)
      (m : Modification D' x T), g.IsPush f (inducedModification (algHomEquivSpec
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel : L →ₐ[k] L ⧸ P.borel)) m) := by
  obtain ⟨l, hl⟩ := exists_borel_eq_attractorIdeal hL P
  have key (J : Ideal L) [J.IsHopfIdeal k] (hJ : J = attractorIdeal (innerAction P.torus) l)
      {T : SchemeTorsor ((Spec (.of (L ⧸ J))).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
      (g : Modification D x (inducedAlong (algHomEquivSpec
        (Bialgebra.Quotient.mkBialgHom (R := k) J : L →ₐ[k] L ⧸ J)) T)) :
      ∃ (D' : Type u) (_ : CommRing D') (_ : IsDomain D') (_ : Algebra k D')
        (_ : Algebra.FiniteType k D') (f : D →ₐ[k] D') (_ : Function.Injective f)
        (m : Modification D' x T), g.IsPush f (inducedModification (algHomEquivSpec
          (Bialgebra.Quotient.mkBialgHom (R := k) J : L →ₐ[k] L ⧸ J)) m) := by
    subst hJ
    exact exists_isPush_inducedModification hL ((attractorIdeal_le_borel_iff hL P l).1 hl.ge) g
  exact key P.borel hl g

/-- **The Borel degree of a family of modifications** over a domain, after an extension of the
domain: it is larger by at most the order of the poles, on the weights of the representation. -/
theorem HasBorelDegree.exists_push_source {P : BorelTorus k L Λ}
    {Q : SchemeTorsor P.ambientGroup (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {d : Λ →+ ℤ}
    (hQ : HasBorelDegree P ⟨.of k R, Q⟩ d) {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] (m : Modification D x Q) :
    ∃ (D' : Type u) (_ : CommRing D') (_ : IsDomain D') (_ : Algebra k D')
      (_ : Algebra.FiniteType k D') (f : D →ₐ[k] D') (_ : Function.Injective f) (d' : Λ →+ ℤ),
      HasBorelDegree P ⟨.of k D', (m.push f).source⟩ d' ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → L} {χ : Fin n → Λ} (_ : FDComod.IsComatrix (k := k) c)
        (_ : ∀ p q, P.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
        {N : I → ℤ}, HasPolesLE N c m.off → ∀ p, d' (χ p) ≤ d (χ p) + ∑ i, N i := by
  classical
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := hQ
  have hinj := P.productHom_injective (P.injective_torus_radical hL)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hL
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  let π := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  let wB : TorsorMapAlong π B Q := ⟨j, hj.comp_proj.trans (Category.comp_id _), hj.equivariant⟩
  let wF : TorsorMapAlong ρ B F := ⟨t, ht'.1.trans (Category.comp_id _), ht'.2⟩
  obtain ⟨a, ha⟩ := exists_reduction_of_isPush (algHomEquivSpec (π : L →ₐ[k] L ⧸ P.borel))
    wB.hom_proj wB.act_hom m
  obtain ⟨D', _, _, _, _, f, hf, ⟨f', N, o⟩, h⟩ := exists_isPush_inducedModification_borel hL P
    ⟨m.map, m.source, a⟩
  obtain ⟨h₀, -⟩ := id h
  change f.comp m.map = f' at h₀
  subst h₀
  obtain ⟨i, hi, hi', hN⟩ := ha h (m.isPush_push f)
  let wN : TorsorMapAlong π N (m.push f).source := ⟨i, hi, hi'⟩
  obtain ⟨F', t', h₁, h₂⟩ := SchemeTorsor.exists_induced_of_monHom (borelProjection ρ) N
  let wF' : TorsorMapAlong ρ N F' := ⟨t', h₁, h₂⟩
  obtain ⟨d', hd'⟩ := exists_hasFibreDegree_character_of_isDomain F'
  refine ⟨D', _, ‹_›, _, ‹_›, f, hf, d', ⟨N, F', i, t', ⟨hi.trans (Category.comp_id _).symm, hi'⟩,
    (inducesTorusTorsor_iff hinj hρ).2 ⟨h₁.trans (Category.comp_id _).symm, h₂⟩, hd'⟩,
    fun {n c χ} hc hχ {M} hM p ↦ ?_⟩
  -- the diagonal coefficients are characters of the Borel subgroup
  obtain ⟨l, hl⟩ := exists_isContraction_borel hL hρ
  have h₀ := comatrix_mem_grading (φ := P.torusRestriction) (isComatrix_comp π hc) hχ p p
  have key : ρ (AddMonoidAlgebra.single (χ p) 1) = π (c p p) := by
    refine (congrArg ρ ?_).trans (hl.apply_apply_of_eq_zero (by rw [sub_self, map_zero]) h₀)
    exact ((hχ p p).trans (if_pos rfl)).symm
  let g : GroupLike k (L ⧸ P.borel) :=
    ⟨_, (AddMonoidAlgebra.isGroupLikeElem_single_one (χ p)).map ρ⟩
  exact (((hM.of_isPush hc (m.isPush_push f)).of_torsorMapAlong wB wN (fun h₃ h₄ ↦
    comp_eq_comp_of_heq (hN h₃ h₄) rfl rfl rfl rfl .rfl .rfl .rfl .rfl) hc).degree_le
    (isComatrix_comp π hc) (g := g) (Submodule.subset_span ⟨(p, p), key.symm⟩)
    (hasFibreDegree_characterTorsor wF (g := g) rfl (hF (χ p)))
    (hasFibreDegree_characterTorsor wF' (g := g) rfl (hd' (χ p)))).1

end Borel

end MainEquivalence
