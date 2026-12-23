import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.NeighbourhoodChart

/-!
# A torsor with connection on the chart of the first neighbourhood

Over the chart of the first neighbourhood the inverse image of a torsor along the first projection
has an algebra `T₁` over the dual numbers.  The algebra `T` of the torsor maps to it, the rows of
`T₁` are `v + ε w` for rows `v`, `w` of `T`, restriction to the diagonal takes the constant part and
the transport of a connection with derivation `δ` is `a ↦ a - ε δ a`.

## Main results

* `LanglandsSpectral.bijective_mapRows_dualNumber`
* `LanglandsSpectral.exists_neighbourhoodHom`
* `LanglandsSpectral.exists_transportHom`
* `LanglandsSpectral.exists_diagonalHom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry TrivSqZeroExt
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.SchemeTorsor (ConnectionAlongFst MapOver pointAlong)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

section Algebra

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {T₁ : AffineTorsor k H (DualNumber B)}
  (f₁ : AffineTorsor.Hom (inlAlgHom k B B) T T₁) {n : ℕ} {c : Fin n → Fin n → H}

/-- **Rows over dual numbers are `v + ε w` for unique rows `v` and `w`.** -/
theorem bijective_mapRows_dualNumber (hc : FDComod.IsComatrix (k := k) c) :
    Function.Bijective fun p : T.rows c × T.rows c =>
      f₁.mapRows p.1 + (inr 1 : DualNumber B) • f₁.mapRows p.2 := by
  let _ : Algebra B T₁ :=
    ((algebraMap (DualNumber B) T₁).comp (algebraMap B (DualNumber B))).toAlgebra
  have : IsScalarTower B (DualNumber B) T₁ := IsScalarTower.of_algebraMap_eq (R := B)
    (S := DualNumber B) (A := T₁) fun _ => rfl
  let g : T.rows c →ₗ[B] T₁.rows c :=
    { toFun := f₁.mapRows
      map_add' := map_add f₁.mapRows
      map_smul' := fun b v => (f₁.mapRows_smul b v).trans
        (algebraMap_smul (DualNumber B) b _) }
  let e := LinearEquiv.ofBijective (g.liftBaseChange (DualNumber B))
    (f₁.bijective_liftBaseChange_rows (fun _ => rfl) hc g fun _ => rfl)
  let p₀ : DualNumber B ⊗[B] T.rows c →ₗ[B] T.rows c :=
    (TensorProduct.lid B (T.rows c)).toLinearMap ∘ₗ (fstHom B B B).toLinearMap.rTensor _
  let p₁ : DualNumber B ⊗[B] T.rows c →ₗ[B] T.rows c :=
    (TensorProduct.lid B (T.rows c)).toLinearMap ∘ₗ (sndHom B B).rTensor _
  let i : T.rows c × T.rows c → DualNumber B ⊗[B] T.rows c := fun p =>
    (1 : DualNumber B) ⊗ₜ p.1 + (inr 1 : DualNumber B) ⊗ₜ p.2
  have hi : Function.Bijective i := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => (p₀ z, p₁ z), fun p => ?_, fun z => ?_⟩
    · simp [i, p₀, p₁]
    · induction z using TensorProduct.induction_on with
      | zero => simp [i, p₀, p₁]
      | add x y hx hy =>
        simp only [i, map_add, TensorProduct.tmul_add] at hx hy ⊢
        conv_rhs => rw [← hx, ← hy]
        abel
      | tmul x v =>
        simp only [i, p₀, p₁, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, ← TensorProduct.smul_tmul,
          ← TensorProduct.add_tmul]
        exact congrArg (fun y : DualNumber B => y ⊗ₜ[B] v)
          (by ext <;> simp [-DualNumber.inr_eq_smul_eps])
  have h : (fun p : T.rows c × T.rows c =>
      f₁.mapRows p.1 + (inr 1 : DualNumber B) • f₁.mapRows p.2) = e ∘ i :=
    funext fun p => by simp [e, g, i, -DualNumber.inr_eq_smul_eps]
  rw [h]
  exact e.bijective.comp hi

variable (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- Rows times `-ε` determine the rows. -/
theorem eq_of_neg_inr_smul_mapRows_eq {v w : T.rows c}
    (h : (-inr 1 : DualNumber B) • f₁.mapRows v = (-inr 1 : DualNumber B) • f₁.mapRows w) :
    v = w := by
  have h' : (inr 1 : DualNumber B) • f₁.mapRows v = (inr 1 : DualNumber B) • f₁.mapRows w :=
    neg_injective (((neg_smul _ _).symm.trans h).trans (neg_smul _ _))
  exact congrArg Prod.snd ((bijective_mapRows_dualNumber f₁ hc).1
    (a₁ := ((0 : T.rows c), v)) (a₂ := ((0 : T.rows c), w)) (congrArg (f₁.mapRows 0 + ·) h'))

variable {f₀ : AffineTorsor.Hom (fstHom k B B) T₁ T}
  (hf₀ : ∀ a, f₀.toAlgHom (f₁.toAlgHom a) = a)

omit f₁ in
/-- The retraction kills multiples of `ε`. -/
theorem mapRows_neg_inr_smul (z : T₁.rows c) :
    f₀.mapRows ((-inr 1 : DualNumber B) • z) = 0 := by
  rw [f₀.mapRows_smul]
  simp [-DualNumber.inr_eq_smul_eps]

include hc hf₀ in
/-- The rows killed by the retraction are the multiples of `-ε`. -/
theorem exists_eq_neg_inr_smul_mapRows {z : T₁.rows c} (hz : f₀.mapRows z = 0) :
    ∃ w : T.rows c, z = (-inr 1 : DualNumber B) • f₁.mapRows w := by
  obtain ⟨⟨v, w⟩, rfl⟩ := (bijective_mapRows_dualNumber f₁ hc).2 z
  have hv : v = 0 := by
    rw [map_add, f₀.mapRows_smul] at hz
    refine Eq.trans ?_ hz
    rw [show fstHom k B B (inr 1) = 0 by simp [-DualNumber.inr_eq_smul_eps], zero_smul, add_zero]
    exact Subtype.ext (funext fun i => (hf₀ _).symm)
  refine ⟨-w, ?_⟩
  simp [hv, neg_smul, smul_neg, map_neg, -DualNumber.inr_eq_smul_eps]

omit hc in
/-- Constants pass multiples of `ε`. -/
theorem inl_smul_smul_mapRows (b : B) (x : DualNumber B) (v : T.rows c) :
    (inl b : DualNumber B) • x • f₁.mapRows v = x • f₁.mapRows (b • v) :=
  (smul_comm _ _ _).trans (congrArg (x • ·) (f₁.mapRows_smul b v).symm)

omit hc in
/-- The difference of the rows of the transport and the plain map. -/
theorem mapRows_sub_eq {φ : B →ₐ[k] DualNumber B} {f₂ : AffineTorsor.Hom φ T T₁}
    {δ : Derivation k T.A T.A}
    (hf₂ : ∀ a, f₂.toAlgHom a =
      f₁.toAlgHom a - algebraMap (DualNumber B) T₁ (inr 1) * f₁.toAlgHom (δ a))
    {v w : T.rows c} (hw : ∀ i, (w : Fin n → T) i = δ ((v : Fin n → T) i)) :
    f₂.mapRows v - f₁.mapRows v = (-inr 1 : DualNumber B) • f₁.mapRows w := by
  refine Subtype.ext (funext fun i => ?_)
  show f₂.toAlgHom ((v : Fin n → T) i) - f₁.toAlgHom ((v : Fin n → T) i) =
    (-inr 1 : DualNumber B) • f₁.toAlgHom ((w : Fin n → T) i)
  rw [hf₂, hw, Algebra.smul_def, map_neg, neg_mul, sub_sub_cancel_left]

omit hc in
/-- Multiples of `ε` along a map of charts that scales `ε` by `h`. -/
theorem mapRows_neg_inr_smul_of_comp {B' : Type u} [CommRing B'] [Algebra k B']
    {T' : AffineTorsor k H B'} {T₁' : AffineTorsor k H (DualNumber B')}
    {f₁' : AffineTorsor.Hom (inlAlgHom k B' B') T' T₁'} {ψ : B →ₐ[k] B'}
    {Φ : DualNumber B →ₐ[k] DualNumber B'} {F : AffineTorsor.Hom ψ T T'}
    {F₁ : AffineTorsor.Hom Φ T₁ T₁'} {h : B'} (hΦ : Φ (inr 1) = inr h)
    (hF : F₁.toAlgHom.comp f₁.toAlgHom = f₁'.toAlgHom.comp F.toAlgHom) (v : T.rows c) :
    F₁.mapRows ((-inr 1 : DualNumber B) • f₁.mapRows v) =
      (-inr 1 : DualNumber B') • f₁'.mapRows (h • F.mapRows v) := by
  have e : F₁.mapRows (f₁.mapRows v) = f₁'.mapRows (F.mapRows v) :=
    Subtype.ext (funext fun i => DFunLike.congr_fun hF _)
  rw [F₁.mapRows_smul, f₁'.mapRows_smul, smul_smul, e, map_neg, hΦ]
  exact congrArg (· • f₁'.mapRows (F.mapRows v))
    (by ext <;> simp [-DualNumber.inr_eq_smul_eps])

end Algebra

/-- An isomorphism of inverse images, then its inverse and the projection, is the projection. -/
theorem comp_inv_compOver_ofPullback {Base : Scheme.{u}} {G : Over Base} [GrpObj G]
    {Y N T : Over Base} {P : SchemeTorsor G Y} {f : N ⟶ Y} {Q : SchemeTorsor G N}
    (e : P.pullback f ≅ Q) {l : T ⟶ (P.pullback f).tot} {p : T ⟶ P.tot}
    (hl : l ≫ P.pullbackFst f = p) :
    (l ≫ e.hom.hom) ≫
      ((MapOver.ofIso e.symm).compOver (MapOver.ofPullback P f) (Category.id_comp _)).hom = p := by
  show (l ≫ e.hom.hom) ≫ e.inv.hom ≫ P.pullbackFst f = p
  rw [Category.assoc, ← Category.assoc e.hom.hom, ← SchemeTorsor.comp_hom, Iso.hom_inv_id,
    SchemeTorsor.id_hom, Category.id_comp, hl]

/-- Moving a point against a connection undoes moving it along. -/
theorem transport_eq_of_pointAlong {Base : Scheme.{u}} {G : Over Base} [GrpObj G]
    {X Z T : Over Base} [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ Z)}
    (C : P.ConnectionAlongFst) {c : T ⟶ firstOver X ⊗ Z} {p y : T ⟶ P.tot}
    (hp : p ≫ P.proj = c ≫ firstSnd X ▷ Z) {x : T ⟶ (P.pullback (firstFst X ▷ Z)).tot}
    (hx : x ≫ P.pullbackFst _ = y) (hxc : x ≫ (P.pullback (firstFst X ▷ Z)).proj = c)
    (h : pointAlong C.iso c p hp = y) : x ≫ C.transport.hom = p := by
  have hl : (P.isPullback_pullbackFst (firstSnd X ▷ Z)).lift p c hp ≫ C.iso.hom.hom = x := by
    refine (P.isPullback_pullbackFst (firstFst X ▷ Z)).hom_ext ?_ ?_
    · rw [hx, Category.assoc, ← h, pointAlong]
    · rw [Category.assoc, C.iso.hom.hom_proj, IsPullback.lift_snd, hxc]
  rw [← hl, ConnectionAlongFst.transport_hom]
  exact comp_inv_compOver_ofPullback _ (IsPullback.lift_fst _ _ _ _)

section Displacement

variable {k A A' : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']

/-- A map followed by a multiple of square zero of a derivation is a map of algebras. -/
theorem exists_algHom_sub_mul (f : A →ₐ[k] A') (δ : Derivation k A A) {e : A'} (he : e * e = 0) :
    ∃ ψ : A →ₐ[k] A', ∀ a, ψ a = f a - e * f (δ a) :=
  ⟨AlgHom.ofLinearMap (f.toLinearMap - LinearMap.mulLeft k e ∘ₗ f.toLinearMap ∘ₗ (δ : A →ₗ[k] A))
    (by simp) fun a b => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
        map_mul]
      linear_combination (-(f (δ a) * f (δ b))) * he,
    fun _ => rfl⟩

end Displacement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S : Type u} [CommRing S] [Algebra k S] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} {D : Derivation k S S}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (r : AffineRestriction P (prodChart j R))
  (r₁ : AffineRestriction (P.pullback (firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k))))
    (neighbourhoodChart j D))

/-- The algebra of the torsor maps to that over the chart of the neighbourhood. -/
theorem exists_neighbourhoodHom :
    ∃ f₁ : AffineTorsor.Hom (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S)) r.torsor r₁.torsor,
      algHomEquivSpec f₁.toAlgHom ≫ r.point = r₁.point ≫ P.pullbackFst _ :=
  r.exists_hom r₁ (MapOver.ofPullback P _) (neighbourhoodChart_firstFst j D).symm

/-- The point of the chart of the neighbourhood under the transport. -/
theorem point_transport_eq_of_pointAlong (C : P.ConnectionAlongFst)
    {c : (Spec (.of r₁.torsor.A)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    {p y : (Spec (.of r₁.torsor.A)).asOver (Spec (.of k)) ⟶ P.tot}
    (hp : p ≫ P.proj = c ≫ firstSnd X ▷ _) (hy : r₁.point ≫ P.pullbackFst _ = y)
    (hc : r₁.point ≫ (P.pullback _).proj = c) (h : pointAlong C.iso c p hp = y) :
    r₁.point ≫ C.transport.hom = p :=
  transport_eq_of_pointAlong C hp hy hc h

variable {r r₁}
  {f₁ : AffineTorsor.Hom (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S)) r.torsor r₁.torsor}

/-- **Restriction to the diagonal is a retraction killing `ε`.** -/
theorem exists_diagonalHom
    (hf₁ : algHomEquivSpec f₁.toAlgHom ≫ r.point = r₁.point ≫ P.pullbackFst _) :
    ∃ f₀ : AffineTorsor.Hom (fstHom k (R ⊗[k] S) (R ⊗[k] S)) r₁.torsor r.torsor,
      algHomEquivSpec f₀.toAlgHom ≫ r₁.point = r.point ≫ (ConnectionAlongFst.onDiagonal P).hom ∧
        ∀ a, f₀.toAlgHom (f₁.toAlgHom a) = a := by
  have w : algHomEquivSpec (fstHom k (R ⊗[k] S) (R ⊗[k] S)) ≫ neighbourhoodChart j D =
      prodChart j R ≫ firstDiag X ▷ _ := by
    refine firstOver_whiskerRight_hom_ext ?_ ?_
    · rw [Category.assoc, neighbourhoodChart_firstFst, ← algHomEquivSpec_comp_assoc,
        Category.assoc, SchemeTorsor.firstDiag_whisker_fst, Category.comp_id,
        show (fstHom k (R ⊗[k] S) (R ⊗[k] S)).comp (inlAlgHom k _ _) = AlgHom.id k _ from
          AlgHom.ext fun b => by simp, algHomEquivSpec_id, Category.id_comp]
    · rw [Category.assoc, neighbourhoodChart_firstSnd, ← algHomEquivSpec_comp_assoc,
        Category.assoc, SchemeTorsor.firstDiag_whisker_snd, Category.comp_id,
        show (fstHom k (R ⊗[k] S) (R ⊗[k] S)).comp (backDisplacement D) = AlgHom.id k _ from
          AlgHom.ext fun b => by simp, algHomEquivSpec_id, Category.id_comp]
  obtain ⟨f₀, hf₀⟩ := r₁.exists_hom r (ConnectionAlongFst.onDiagonal P) w
  refine ⟨f₀, hf₀, DFunLike.congr_fun (r.algHom_ext (g := f₀.toAlgHom.comp f₁.toAlgHom)
    (g' := AlgHom.id k _) ?_ (AlgHom.ext fun b => ?_))⟩
  · rw [algHomEquivSpec_comp_assoc, hf₁, reassoc_of% hf₀, algHomEquivSpec_id, Category.id_comp]
    exact (congrArg (r.point ≫ ·) (ConnectionAlongFst.onDiagonal_ofPullback P)).trans
      (Category.comp_id _)
  · simp [f₁.map_algebraMap, f₀.map_algebraMap]

variable {C : P.ConnectionAlongFst} {δ : Derivation k r.torsor.A r.torsor.A}

/-- **The transport of a connection with derivation `δ` is `a ↦ a - ε δ a`.** -/
theorem exists_transportHom (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
    (hC : C.HasDerivation r δ)
    (hf₁ : algHomEquivSpec f₁.toAlgHom ≫ r.point = r₁.point ≫ P.pullbackFst _) :
    ∃ f₂ : AffineTorsor.Hom (backDisplacement D) r.torsor r₁.torsor,
      algHomEquivSpec f₂.toAlgHom ≫ r.point = r₁.point ≫ C.transport.hom ∧
        ∀ a, f₂.toAlgHom a = f₁.toAlgHom a -
          algebraMap (DualNumber (R ⊗[k] S)) r₁.torsor.A (inr 1) * f₁.toAlgHom (δ a) := by
  obtain ⟨f₂, hf₂⟩ := r.exists_hom r₁ C.transport (neighbourhoodChart_firstSnd j D).symm
  refine ⟨f₂, hf₂, ?_⟩
  set ε : r₁.torsor.A := algebraMap (DualNumber (R ⊗[k] S)) r₁.torsor.A (inr 1) with hε
  have he : ε * ε = 0 := by rw [hε, ← map_mul, inr_mul_inr, map_zero]
  obtain ⟨ψ, hψ⟩ := exists_algHom_sub_mul f₁.toAlgHom δ he
  have hbase : ψ.comp (IsScalarTower.toAlgHom k (R ⊗[k] S) r.torsor.A) =
      (IsScalarTower.toAlgHom k (DualNumber (R ⊗[k] S)) r₁.torsor.A).comp (backDisplacement D) :=
    AlgHom.ext fun b => by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hψ, hδ.apply_algebraMap,
        f₁.map_algebraMap, hε, ← map_mul, ← map_sub]
      exact congrArg _ (by ext <;> simp [-DualNumber.inr_eq_smul_eps])
  obtain ⟨c, hcdef⟩ : ∃ c, c = algHomEquivSpec
      (IsScalarTower.toAlgHom k (DualNumber (R ⊗[k] S)) r₁.torsor.A) ≫ neighbourhoodChart j D :=
    ⟨_, rfl⟩
  have hp : (algHomEquivSpec ψ ≫ r.point) ≫ P.proj = c ≫ firstSnd X ▷ _ := by
    rw [hcdef, SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj, hbase,
      algHomEquivSpec_comp_assoc,
      Category.assoc, neighbourhoodChart_firstSnd]
  have hc : c ≫ firstFst X ▷ _ = (algHomEquivSpec f₁.toAlgHom ≫ r.point) ≫ P.proj := by
    rw [hcdef, SchemeTorsor.ConnectionAlongFst.algHomEquivSpec_point_proj, Category.assoc,
      neighbourhoodChart_firstFst, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun b => (f₁.map_algebraMap b).symm)
  have hG : ∀ a, f₁.toAlgHom a = ψ a + ε * ψ (δ a) := fun a => by
    rw [hψ, hψ]
    linear_combination f₁.toAlgHom (δ (δ a)) * he
  have hpa := hC r₁.torsor.A ψ f₁.toAlgHom ε he hG c hp hc
  have hpt : r₁.point ≫ C.transport.hom = algHomEquivSpec ψ ≫ r.point := by
    exact point_transport_eq_of_pointAlong (r₁ := r₁) C hp hf₁.symm
      (r₁.point_proj.trans hcdef.symm) hpa
  intro a
  rw [← hψ]
  refine DFunLike.congr_fun (r.algHom_ext (hf₂.trans hpt) ?_) a
  rw [hbase]
  exact AlgHom.ext f₂.map_algebraMap

end SatakeTheory.RankOne.LanglandsSpectral

end
