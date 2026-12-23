import Canon.Lemmas.MainEquivalence.Parabolic.PoleOrder
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct

/-!
# Modifications of torsors with a reduction

Let `H → G` be a homomorphism of affine groups, and let a torsor under `G` come from one under `H`.
If each loop of `G` is the product of an arc and a loop of `H`, then the modifications of the torsor
come from modifications of the torsor under `H`. Their poles are the same.

## Main results

* `MainEquivalence.exists_reduction_modification`: modifications come with a reduction.
* `MainEquivalence.HasPolesLE.of_torsorMapAlong`: the poles of the reduction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace LanglandsSpectral.HomAlong

variable {k H L S K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing S] [Algebra k S] [CommRing K] [Algebra k K] {π : H →ₐc[k] L}
  {χ : S →ₐ[k] K} {T : AffineTorsor k H S} {V : AffineTorsor k L K}

/-- **A reduction of a torsor over a larger ring** with a point that is one of the torsor comes from
a reduction of the torsor. -/
theorem exists_comp_eq_of_point (u : HomAlong π χ T V) {s : T.A →ₐ[k] S}
    (hs : ∀ b, s (algebraMap S T.A b) = b) {v : V.A →ₐ[k] K}
    (hv : ∀ e, v (algebraMap K V.A e) = e) (h : v.comp u.toAlgHom = χ.comp s) :
    ∃ (U : AffineTorsor k L S) (w : HomAlong π (AlgHom.id k S) T U) (j : AffineTorsor.Hom χ U V),
      j.toAlgHom.comp w.toAlgHom = u.toAlgHom := by
  obtain ⟨U, w, t, ht, htw⟩ := exists_homAlong_of_point π (ψ := AlgHom.id k S) s hs
  obtain ⟨φ, hφ⟩ := U.exists_hom_unit_of_section { t with commutes' := ht }
  obtain ⟨φ', hφ'⟩ := V.exists_hom_unit_of_section { v with commutes' := hv }
  obtain ⟨j, hj, -⟩ := φ.existsUnique_extend (χ := χ) (χ' := Algebra.ofId k K)
    (fun c ↦ (χ.commutes c).symm) φ'
  refine ⟨U, w, j, ?_⟩
  have h₁ : U.act (U.baseMap.comp t) (AffineTorsor.homPoint φ) = AlgHom.id k U.A := hφ
  have h₂ : V.act (V.baseMap.comp v) (AffineTorsor.homPoint φ') = AlgHom.id k V.A := hφ'
  have h₃ : pointsMap k L j.toAlgHom (AffineTorsor.homPoint φ) = AffineTorsor.homPoint φ' :=
    congrArg (Points.ofAlgHom k L) hj
  have h₄ : j.toAlgHom.comp U.baseMap = V.baseMap.comp χ := AlgHom.ext j.map_algebraMap
  have h₅ := (w.act_comp (U.baseMap.comp t) (AffineTorsor.homPoint φ)).symm.trans
    (congrArg (AlgHom.comp · w.toAlgHom) h₁)
  have h₆ := (u.act_comp (V.baseMap.comp v) (AffineTorsor.homPoint φ')).symm.trans
    (congrArg (AlgHom.comp · u.toAlgHom) h₂)
  rw [AlgHom.id_comp] at h₅ h₆
  rw [← h₅, ← h₆, T.comp_act, Points.pointsMap_comap, h₃, AlgHom.comp_assoc, AlgHom.comp_assoc, h,
    htw, ← AlgHom.comp_assoc, h₄, AlgHom.comp_assoc]

/-- **Reductions extend** if the points of the group over the larger ring are products of points
over the smaller ring and points of the subgroup. -/
theorem exists_comp_eq_of_forall_exists (u : HomAlong π χ T V)
    (hχ : ∀ g : Points k H K, ∃ a p, pointsMap k H χ a * Points.comap π p = g)
    {s : T.A →ₐ[k] S} (hs : ∀ b, s (algebraMap S T.A b) = b) {v : V.A →ₐ[k] K}
    (hv : ∀ e, v (algebraMap K V.A e) = e) :
    ∃ (U : AffineTorsor k L S) (w : HomAlong π (AlgHom.id k S) T U) (j : AffineTorsor.Hom χ U V),
      j.toAlgHom.comp w.toAlgHom = u.toAlgHom := by
  obtain ⟨g, hg, -⟩ := T.existsUnique_act_eq (χ.comp s) (v.comp u.toAlgHom) fun b ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hs, u.map_algebraMap, hv]
  obtain ⟨a, p, rfl⟩ := hχ g
  refine u.exists_comp_eq_of_point (s := T.act s a) (v := V.act v p⁻¹)
    (fun b ↦ (T.act_algebraMap _ _ b).trans (hs b))
    (fun e ↦ (V.act_algebraMap _ _ e).trans (hv e)) ?_
  rw [u.act_comp, ← hg, ← T.act_mul, map_inv, mul_inv_cancel_right, T.comp_act]

end LanglandsSpectral.HomAlong

namespace MainEquivalence

section Reduction

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  (r : L →ₐc[k] H) [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {f : R →ₐ[k] A}

/-- **Modifications of an induced torsor** come from modifications of the torsor, if the loops of
the larger group are products of arcs and of loops of the smaller group. -/
theorem exists_isPush_inducedOff [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
    (hI : ∀ g : Points k L (puncturedRing (paramTuple x f)), ∃ a p,
      pointsMap k L (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) _) a *
        Points.comap r p = g)
    {V : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (off : MapOver (graphsComplementι (paramTuple x f))
      ((inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) P).pullback (offToBase x f)) V)
    {v₀ : AffineRestriction V (discι (paramTuple x f))}
    {s : v₀.torsor.A →ₐ[k] discRing (paramTuple x f)} (hs : ∀ b, s (algebraMap _ _ b) = b)
    {t : (puncturedTorsor x P f).A →ₐ[k] puncturedRing (paramTuple x f)}
    (ht : ∀ b, t (algebraMap _ _ b) = b) :
    ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of A)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N),
      Modification.IsPush (AlgHom.id k A) ⟨f, V, off⟩
        ⟨f, _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩ := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_isAffineModel off v₀
  obtain ⟨E', p', φ', hp'⟩ := ((puncturedAlong r x P f).compHom ψ₀
    (χ := IsScalarTower.toAlgHom k _ _) fun _ ↦ rfl).exists_comp_eq_of_forall_exists hI hs ht
  obtain ⟨N, o, e, he, hφ⟩ := Modification.exists_of_affineTorsor f E' φ'
  obtain ⟨v⟩ := exists_affineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
    (discι (paramTuple x f))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o) v
  obtain ⟨p, hp⟩ : ∃ p : HomAlong r (AlgHom.id k _) v.torsor E',
      algHomEquivSpec p.toAlgHom ≫ v.point = (⟨E', e, he⟩ : AffineRestriction N _).point ≫
        toInducedAlong _ N :=
    exists_homAlong_point (alongInduced r N) v ⟨E', e, he⟩
  obtain ⟨a, ha, -⟩ := p.existsUnique_comp_eq p'
  have h : ψ.toAlgHom.comp a.toAlgHom = ψ₀.toAlgHom := by
    refine (puncturedAlong r x P f).toAlgHom_eq_of_comp_eq
      (p := homAlongId (ψ.comp a (χ := IsScalarTower.toAlgHom k _ _) fun _ ↦ rfl))
      (q := homAlongId ψ₀) ?_
    change (puncturedAlong r x P f).toAlgHom.comp (ψ.toAlgHom.comp a.toAlgHom) =
      (puncturedAlong r x P f).toAlgHom.comp ψ₀.toAlgHom
    rw [← AlgHom.comp_assoc, ← comp_eq_of_isAffineModel r hφ hψ hp, AlgHom.comp_assoc, ha]
    exact hp'
  have hg : (AlgHom.id k A).comp f = f := AlgHom.id_comp f
  refine ⟨N, o, Modification.isPush_of_hom (M := ⟨f, V, off⟩)
    (M' := ⟨f, _, inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) o⟩) hg hψ₀ hψ
    { toAlgHom := a.toAlgHom
      isEquivariant := a.isEquivariant
      map_algebraMap := fun b ↦ (a.map_algebraMap b).trans (by rw [discHom_id]) } fun b ↦ ?_⟩
  exact (DFunLike.congr_fun h b).trans (puncturedChange_id x _ rfl hg _).symm

/-- **Modifications of a torsor with a reduction** come with a reduction. -/
theorem exists_reduction_modification [Algebra.FinitePresentation k H]
    [Algebra.FinitePresentation k L]
    (hI : ∀ g : Points k L (puncturedRing (paramTuple x f)), ∃ a p,
      pointsMap k L (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) _) a *
        Points.comap r p = g)
    {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {V : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))} (j : TorsorMapAlong r P Q)
    (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) V)
    {v₀ : AffineRestriction V (discι (paramTuple x f))}
    {s : v₀.torsor.A →ₐ[k] discRing (paramTuple x f)} (hs : ∀ b, s (algebraMap _ _ b) = b)
    {t : (puncturedTorsor x P f).A →ₐ[k] puncturedRing (paramTuple x f)}
    (ht : ∀ b, t (algebraMap _ _ b) = b) :
    ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of A)).asOver (Spec (.of k))))
      (o : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N)
      (j' : TorsorMapAlong r N V), ∀ {T : Over (Spec (CommRingCat.of k))}
        {p : T ⟶ (P.pullback (offToBase x f)).tot} {q : T ⟶ (Q.pullback (offToBase x f)).tot},
        q ≫ Q.pullbackFst _ = p ≫ P.pullbackFst _ ≫ j.hom →
          q ≫ (Q.pullback _).proj = p ≫ (P.pullback _).proj →
            q ≫ off.hom = p ≫ o.hom ≫ j'.hom := by
  let π := algHomEquivSpec (r : L →ₐ[k] H)
  obtain ⟨θ, hθ⟩ := SatakeTheory.Tori.exists_mapOver_of_equivariant π rfl j.hom j.hom_proj j.act_hom
  let κ := θ.restrict (j := offToBase x f) (j' := offToBase x f) (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨N, o, hg, w, hw⟩ := exists_isPush_inducedOff r hI
    (κ.compOver off (Category.id_comp _)) hs ht
  have hw' : (inducedOff π o).hom ≫ w.hom = κ.hom ≫ off.hom :=
    hw.trans ((congrArg (· ≫ _) (Modification.offMap_id hg)).trans (Category.id_comp _))
  have hid := Modification.whiskerLeft_algHomEquivSpec_id (X := X) (A := A)
  refine ⟨N, o, ⟨toInducedAlong π N ≫ w.hom, ?_, ?_⟩, fun {T p q} h h' ↦ ?_⟩
  · rw [Category.assoc, w.isPullback.w, hid, Category.comp_id, toInducedAlong_proj]
  · rw [reassoc_of% act_toInducedAlong π N, w.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc]
  · let E := inducedAlong π P
    let q' : T ⟶ (E.pullback (offToBase x f)).tot :=
      (E.isPullback_pullbackFst (offToBase x f)).lift (p ≫ P.pullbackFst _ ≫ toInducedAlong π P)
        (p ≫ (P.pullback _).proj) (by
          rw [Category.assoc, Category.assoc, toInducedAlong_proj, Category.assoc,
            (P.isPullback_pullbackFst (offToBase x f)).w])
    have h₁ : q' ≫ E.pullbackFst _ = _ := IsPullback.lift_fst _ _ _ _
    have h₂ : q' ≫ (E.pullback _).proj = _ := IsPullback.lift_snd _ _ _ _
    have h₃ : q' ≫ κ.hom = q := (Q.isPullback_pullbackFst (offToBase x f)).hom_ext
      (by rw [Category.assoc, MapOver.restrict_hom_fst, reassoc_of% h₁, hθ, h])
      (by rw [Category.assoc, MapOver.restrict_hom_proj, Category.comp_id, h₂, h'])
    rw [← h₃, Category.assoc, ← hw', ← Category.assoc, comp_inducedOff π o h₁ h₂, Category.assoc,
      Category.assoc]

end Reduction

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {r : L →ₐc[k] H}
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {f : R →ₐ[k] A}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {M : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {o : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
  {off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) M}

/-- **The poles of a modification of a reduction** in the restriction of a representation are at
most those of the modification of the torsor. -/
theorem HasPolesLE.of_torsorMapAlong (j : TorsorMapAlong r P Q) (j' : TorsorMapAlong r N M)
    (hj : ∀ {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (P.pullback (offToBase x f)).tot}
      {q : T ⟶ (Q.pullback (offToBase x f)).tot},
      q ≫ Q.pullbackFst _ = p ≫ P.pullbackFst _ ≫ j.hom →
        q ≫ (Q.pullback _).proj = p ≫ (P.pullback _).proj →
          q ≫ off.hom = p ≫ o.hom ≫ j'.hom) {n : ℕ} {d : Fin n → Fin n → L}
    (hd : FDComod.IsComatrix (k := k) d) {a : I → ℤ} (h : HasPolesLE a d off) :
    HasPolesLE a (fun p q ↦ r (d p q)) o := by
  obtain ⟨v, ψ, hψ, hle⟩ := h
  obtain ⟨e⟩ := exists_affineRestriction N (discι (paramTuple x f))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel o e
  obtain ⟨p, hp⟩ := exists_homAlong_point j' v e
  obtain ⟨s, hs⟩ := exists_homAlong_point j (discRestriction x Q f) (discRestriction x P f)
  obtain ⟨t, ht⟩ := exists_homAlong_point j (puncturedRestriction x Q f)
    (puncturedRestriction x P f)
  have h₁ : t.toAlgHom.comp (discToPunctured x Q f).toAlgHom =
      (discToPunctured x P f).toAlgHom.comp s.toAlgHom := by
    refine (discRestriction x Q f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
    · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
        discToPunctured_point, ht, hs, ← Category.assoc, discToPunctured_point]
    · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]
  have h₂ : (algHomEquivSpec t.toAlgHom ≫ complementPoint x Q f) ≫ off.hom =
      complementPoint x P f ≫ o.hom ≫ j'.hom := by
    refine hj ?_ ?_
    · rw [Category.assoc, complementPoint_fst, ht, ← Category.assoc, complementPoint_fst]
    · rw [Category.assoc, complementPoint_proj, complementPoint_proj, ← algHomEquivSpec_comp_assoc]
      congr 2
      exact AlgHom.ext fun s ↦ by simp [HomAlong.map_algebraMap]
  have h₃ : t.toAlgHom.comp ψ.toAlgHom = φ.toAlgHom.comp p.toAlgHom := by
    refine v.point_ext ?_ (AlgHom.ext fun s ↦ ?_)
    · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hp,
        ← Category.assoc (algHomEquivSpec φ.toAlgHom), hφ, hψ, ← Category.assoc, h₂, Category.assoc]
    · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]
  obtain ⟨W, hW⟩ := exists_map_rowsImage_eq (S := discRing (paramTuple x f)) t hd
  refine ⟨e, φ, hφ, fun m l h ↦ ?_⟩
  rw [← hW s h₁, ← hW p h₃, ← Submodule.map_smul'', ← Submodule.map_smul'']
  exact Submodule.map_mono (hle m l h)

end MainEquivalence
