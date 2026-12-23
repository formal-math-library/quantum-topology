import Canon.Lemmas.MainEquivalence.Parabolic.DetectedPoles

/-!
# Poles of modifications of families of torsors

A modification of a torsor in a family is one of the torsor in each family that the family maps to.
The orders of its poles do not change.

## Main results

* `MainEquivalence.HasPolesLE.of_target`: the poles do not depend on the parameters of the target.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  ClassicalLanglands LanglandsStatement BeilinsonDrinfeldGrassmannian

namespace AlgebraicGeometry.SchemeTorsor.AffineRestriction

variable {k H S S₁ S₂ K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S]
  [Algebra k S] [CommRing S₁] [Algebra k S₁] [CommRing S₂] [Algebra k S₂] [CommRing K] [Algebra k K]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {f : Y ⟶ Y'} {V₁ : AffineTorsor k H S₁}
  {V₂ : AffineTorsor k H S₂} {W : AffineTorsor k H K} {σ₁ : S →ₐ[k] S₁} {τ₁ : S₁ →ₐ[k] K}
  {σ₂ : S →ₐ[k] S₂} {τ₂ : S₂ →ₐ[k] K}

/-- **Squares of maps of the restrictions of torsors** commute if they do so over the base and for
the points of another torsor. -/
theorem hom_hom_eq_of_mapOver (r : AffineRestriction P j) (e : MapOver f P P')
    {b₁ : AffineTorsor.Hom σ₁ r.torsor V₁} {c₁ : AffineTorsor.Hom τ₁ V₁ W}
    {b₂ : AffineTorsor.Hom σ₂ r.torsor V₂} {c₂ : AffineTorsor.Hom τ₂ V₂ W}
    (h : algHomEquivSpec c₁.toAlgHom ≫ algHomEquivSpec b₁.toAlgHom ≫ r.point ≫ e.hom =
      algHomEquivSpec c₂.toAlgHom ≫ algHomEquivSpec b₂.toAlgHom ≫ r.point ≫ e.hom)
    (hσ : ∀ s, τ₁ (σ₁ s) = τ₂ (σ₂ s)) (a : r.torsor.A) :
    c₁.toAlgHom (b₁.toAlgHom a) = c₂.toAlgHom (b₂.toAlgHom a) := by
  have hι : (c₁.toAlgHom.comp b₁.toAlgHom).comp (IsScalarTower.toAlgHom k S r.torsor.A) =
      (c₂.toAlgHom.comp b₂.toAlgHom).comp (IsScalarTower.toAlgHom k S r.torsor.A) :=
    AlgHom.ext fun s ↦ by simp [AffineTorsor.Hom.map_algebraMap, hσ]
  refine DFunLike.congr_fun (r.point_ext (e.isPullback.hom_ext ?_ ?_) hι) a
  · simpa only [algHomEquivSpec_comp, Category.assoc] using h
  · rw [Category.assoc, r.point_proj, ← algHomEquivSpec_comp_assoc, hι, algHomEquivSpec_comp_assoc,
      Category.assoc, r.point_proj]

end AlgebraicGeometry.SchemeTorsor.AffineRestriction

namespace MainEquivalence

section Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S K S' K' : Type u} [CommRing S]
  [CommRing K] [Algebra k S] [Algebra k K] [Algebra S K] [IsScalarTower k S K] [CommRing S']
  [CommRing K'] [Algebra k S'] [Algebra k K'] [Algebra S' K'] [IsScalarTower k S' K']
  {V W : AffineTorsor k H S} {V' W' : AffineTorsor k H S'} {P : AffineTorsor k H K}
  {P' : AffineTorsor k H K'} [Algebra S P] [IsScalarTower S K P] [Algebra S' P']
  [IsScalarTower S' K' P'] {σ : S →ₐ[k] S'} {τ : K →ₐ[k] K'}

/-- Inclusions of lattices of sections after a change of rings. -/
theorem smul_rowsImage_le_of_hom {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hτ : ∀ s, τ (algebraMap S K s) = algebraMap S' K' (σ s))
    {v : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V P}
    {w : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) W P}
    {v' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S' K') V' P'}
    {w' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S' K') W' P'} {a : AffineTorsor.Hom σ V V'}
    {b : AffineTorsor.Hom σ W W'} {t : AffineTorsor.Hom τ P P'}
    (hv : ∀ e, v'.toAlgHom (a.toAlgHom e) = t.toAlgHom (v.toAlgHom e))
    (hw : ∀ e, w'.toAlgHom (b.toAlgHom e) = t.toAlgHom (w.toAlgHom e)) {I J : Ideal S}
    (h : I • v.rowsImage c ≤ J • w.rowsImage c) :
    I.map σ • v'.rowsImage c ≤ J.map σ • w'.rowsImage c := by
  let _ : Algebra S S' := σ.toRingHom.toAlgebra
  let F : (Fin n → P.A) →ₛₗ[σ.toRingHom] Fin n → P'.A :=
    { toFun := fun w ↦ t.toAlgHom ∘ w
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add t.toAlgHom _ _
      map_smul' := fun s w ↦ funext fun i ↦ by
        change t.toAlgHom (s • w i) = σ s • t.toAlgHom (w i)
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply S K P,
          t.map_algebraMap, hτ, IsScalarTower.algebraMap_apply S' K' P'] }
  rw [rowsImage_eq_span hc (fun _ ↦ rfl) v v' a t hv,
    rowsImage_eq_span hc (fun _ ↦ rfl) w w' b t hw]
  exact map_smul_span_image_le F h

end Rows

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {L : Type u} [CommRing L]
  [HopfAlgebra k L] {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {x' : I → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q' : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}

/-- The torsor on the punctured disc lies over the punctured disc. -/
theorem complementPoint_proj_ι (f : R →ₐ[k] A) :
    complementPoint x Q f ≫ (Q.pullback (offToBase x f)).proj ≫ graphsComplementι (paramTuple x f) =
      algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f))
        (puncturedTorsor x Q f).A) ≫ puncturedι (paramTuple x f) ≫ discι (paramTuple x f) := by
  rw [← Category.assoc, complementPoint_proj, Category.assoc, puncturedToComplement_ι]

/-- The restrictions to the discs of the torsors of two families with the same fibre. -/
theorem exists_hom_discRestriction {g : R →ₐ[k] R'} (θ : MapOver (X ◁ algHomEquivSpec g) Q' Q)
    {f : R →ₐ[k] A} {f' : R' →ₐ[k] A} (hg : f'.comp g = f)
    (hy : ∀ i, paramTuple x f i = algHomEquivSpec (AlgHom.id k A) ≫ paramTuple x' f' i) :
    ∃ (s : AffineTorsor.Hom (discHom hy) (discTorsor x' Q' f') (discTorsor x Q f))
      (t : AffineTorsor.Hom (puncturedHom hy) (puncturedTorsor x' Q' f') (puncturedTorsor x Q f)),
      (∀ e, (discToPunctured x Q f).toAlgHom (s.toAlgHom e) =
        t.toAlgHom ((discToPunctured x' Q' f').toAlgHom e)) ∧
      algHomEquivSpec t.toAlgHom ≫ (puncturedRestriction x' Q' f').point ≫ θ.hom =
        (puncturedRestriction x Q f).point := by
  have hD : (algHomEquivSpec (discHom hy) ≫ discToBase x' f') ≫ X ◁ algHomEquivSpec g =
      discToBase x f := by
    rw [discToBase, discHom_comp_discι_assoc, Modification.whiskerLeft_algHomEquivSpec_id,
      Category.id_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp,
      hg, discToBase]
  have hP : (algHomEquivSpec (puncturedHom hy) ≫ puncturedι _ ≫ discToBase x' f') ≫
      X ◁ algHomEquivSpec g = puncturedι _ ≫ discToBase x f := by
    rw [puncturedHom_comp_puncturedι_assoc, Category.assoc, hD]
  obtain ⟨s, hs⟩ := (discRestriction x' Q' f').exists_hom_of_mapOver (discRestriction x Q f)
    (θ.lift (.ofPullback Q _) _ hD) rfl
  obtain ⟨t, ht⟩ := (puncturedRestriction x' Q' f').exists_hom_of_mapOver
    (puncturedRestriction x Q f) (θ.lift (.ofPullback Q _) _ hP) rfl
  have hs' : algHomEquivSpec s.toAlgHom ≫ (discRestriction x' Q' f').point ≫ θ.hom =
      (discRestriction x Q f).point := by
    rw [← Category.assoc, hs, Category.assoc, MapOver.lift_hom_fst]
    rfl
  have ht' : algHomEquivSpec t.toAlgHom ≫ (puncturedRestriction x' Q' f').point ≫ θ.hom =
      (puncturedRestriction x Q f).point := by
    rw [← Category.assoc, ht, Category.assoc, MapOver.lift_hom_fst]
    rfl
  exact ⟨s, t, (discRestriction x' Q' f').hom_hom_eq_of_mapOver θ (by
    rw [hs', discToPunctured_point,
      ← Category.assoc (algHomEquivSpec (discToPunctured x' Q' f').toAlgHom),
      discToPunctured_point, ht']) fun e ↦ (puncturedHom_algebraMap hy e).symm, ht'⟩

/-- **The poles of a modification do not change with the parameters of its target.** -/
theorem HasPolesLE.of_target {g : R →ₐ[k] R'} (hx : paramTuple x g = x')
    (θ : MapOver (X ◁ algHomEquivSpec g) Q' Q) {M : Modification A x Q} {M' : Modification A x' Q'}
    (hg : M'.map.comp g = M.map) (m : MapOver (𝟙 _) M'.source M.source)
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (Q'.pullback (offToBase x' M'.map)).tot}
      {q : T ⟶ (Q.pullback (offToBase x M.map)).tot},
      q ≫ Q.pullbackFst _ = p ≫ Q'.pullbackFst _ ≫ θ.hom →
        q ≫ (Q.pullback _).proj ≫ graphsComplementι _ =
          p ≫ (Q'.pullback _).proj ≫ graphsComplementι _ →
          q ≫ M.off.hom = p ≫ M'.off.hom ≫ m.hom)
    {n : ℕ} {c : Fin n → Fin n → L} (hc : FDComod.IsComatrix (k := k) c) {a : I → ℤ}
    (ha : HasPolesLE a c M'.off) : HasPolesLE a c M.off := by
  obtain ⟨v', ψ', hψ', hle⟩ := ha
  obtain ⟨v⟩ := exists_affineRestriction M.source (discι (paramTuple x M.map))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel M.off v
  have hy (i) : paramTuple x M.map i =
      algHomEquivSpec (AlgHom.id k A) ≫ paramTuple x' M'.map i := by
    have h₀ := congrArg (algHomEquivSpec M'.map ≫ ·) (congrFun hx i)
    rw [algHomEquivSpec_id, Category.id_comp, paramTuple, ← hg, algHomEquivSpec_comp,
      Category.assoc, h₀]
  obtain ⟨s, t, h₁, ht⟩ := exists_hom_discRestriction θ hg hy
  obtain ⟨b, hb⟩ := v'.exists_hom v (ψ := discHom hy) (m.lift (.idMap _ rfl) (𝟙 _)
    (Category.id_comp _)) (by rw [discHom_comp_discι, Modification.whiskerLeft_algHomEquivSpec_id])
  have h₂ : complementPoint x Q M.map ≫ M.off.hom =
      (algHomEquivSpec t.toAlgHom ≫ complementPoint x' Q' M'.map) ≫ M'.off.hom ≫ m.hom := by
    refine h ?_ ?_
    · rw [complementPoint_fst, Category.assoc, reassoc_of% complementPoint_fst, ht]
    · have h₀ : algHomEquivSpec t.toAlgHom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k _ _) =
          algHomEquivSpec (IsScalarTower.toAlgHom k _ _) ≫ algHomEquivSpec (puncturedHom hy) := by
        rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
        exact congrArg algHomEquivSpec (AlgHom.ext fun e ↦ t.map_algebraMap e)
      rw [complementPoint_proj_ι, Category.assoc, complementPoint_proj_ι, reassoc_of% h₀,
        puncturedHom_comp_puncturedι_assoc, discHom_comp_discι,
        Modification.whiskerLeft_algHomEquivSpec_id, Category.comp_id]
  have h₃ := v'.hom_hom_eq_of_mapOver m (b₁ := b) (c₁ := ψ) (b₂ := ψ') (c₂ := t) (by
    rw [← Category.assoc (algHomEquivSpec b.toAlgHom), hb, Category.assoc, MapOver.lift_hom_fst,
      MapOver.idMap_hom, Category.comp_id, hψ, h₂,
      ← Category.assoc (algHomEquivSpec ψ'.toAlgHom), hψ', Category.assoc, Category.assoc])
    fun e ↦ (puncturedHom_algebraMap hy e).symm
  have h₄ (l : I → ℕ) : (∏ i, pointDiscIdeal (paramTuple x' M'.map) i ^ l i).map (discHom hy) =
      ∏ i, pointDiscIdeal (paramTuple x M.map) i ^ l i := by
    refine (map_prod (Ideal.mapHom _) _ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    exact (map_pow (Ideal.mapHom _) _ _).trans
      (congrArg (· ^ l i) (map_pointDiscIdeal_discHom hy i))
  refine ⟨v, ψ, hψ, fun p q hpq ↦ ?_⟩
  rw [← h₄, ← h₄]
  exact smul_rowsImage_le_of_hom hc (puncturedHom_algebraMap hy) h₁ h₃ (hle p q hpq)

end MainEquivalence
