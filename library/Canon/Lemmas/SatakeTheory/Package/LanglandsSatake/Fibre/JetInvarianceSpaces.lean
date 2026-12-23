import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetHomCocycle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PullbackFullness

/-!
# The invariance of a module with its cocycle, on smooth spaces

The jets, the ambient and the maps of the action as smooth spaces and maps: inverse image along
the projections to the ambient is full, so an invariant module has one isomorphism of its inverse
images along the action and the projection which is natural in its endomorphisms and has the
cocycle of the action.

## Main definitions

* `LanglandsSatake.jetSpace`, `LanglandsSatake.ambientSpace`, `LanglandsSatake.sndHom`,
  `LanglandsSatake.jetActionHom`.

## Main results

* `LanglandsSatake.exists_jetShearHom`: the shear.
* `LanglandsSatake.surjective_map_snd_pullback`: fullness.
* `LanglandsSatake.exists_jetInvariance_cocycle`: the maps, the isomorphism, the cocycle.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- Surjectivity of a functor on maps, read at an equal functor between equal categories. -/
theorem surjective_map_of_heq {C D C' D' : Type u₁} {iC : Category.{v₁} C} {iD : Category.{v₁} D}
    {iC' : Category.{v₁} C'} {iD' : Category.{v₁} D'} {F : C ⥤ D} {F' : C' ⥤ D'} {X Y : C}
    {X' Y' : C'} (h : Function.Surjective (F.map : (X ⟶ Y) → _)) (hC : C = C') (hD : D = D')
    (hiC : iC ≍ iC') (hiD : iD ≍ iD') (hF : F ≍ F') (hX : X ≍ X') (hY : Y ≍ Y') :
    Function.Surjective (F'.map : (X' ⟶ Y') → _) := by
  subst hC hD
  cases hiC
  cases hiD
  cases hF
  cases hX
  cases hY
  exact h

variable {k : Type u} [Field k]

/-- The second projection of a product of smooth spaces. -/
abbrev sndHom (X Y : SmoothSpace k) : X.prod Y ⟶ Y :=
  ⟨prod.snd, by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance⟩

/-- The spectrum of a smooth algebra is smooth over the field. -/
theorem smooth_baseOver_of_smooth (C : Type u) [CommRing C] [Algebra k C] [Algebra.Smooth k C] :
    Smooth (baseOver k C).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k C)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom]
  exact RingHom.smooth_algebraMap.2 inferInstance

variable (k) (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- The jets as a smooth space. -/
abbrev jetSpace (N : ℕ) : SmoothSpace k :=
  ⟨parameterSpace (k := k) (JetAlgebra k H (2 * N)),
    have := JetAlgebra.smooth k H (2 * N)
    smooth_baseOver_of_smooth _⟩

variable {k H} (ρ : MatrixRealisation k H) (N : ℕ)

/-- The ambient as a smooth space. -/
abbrev ambientSpace : SmoothSpace k :=
  ⟨ρ.latticeAmbient N k, ρ.smooth_latticeAmbient N k⟩

/-- The action as a map of smooth spaces. -/
abbrev jetActionHom : (jetSpace k H N).prod (ambientSpace ρ N) ⟶ ambientSpace ρ N :=
  ⟨jetAction ρ N, smooth_jetAction ρ N⟩

/-- **The shear in smooth spaces.** -/
theorem exists_jetShearHom :
    ∃ sh r : (jetSpace k H N).prod (ambientSpace ρ N) ⟶ (jetSpace k H N).prod (ambientSpace ρ N),
      sh ≫ r = 𝟙 _ ∧ sh.map ≫ prod.fst = prod.fst ∧ sh ≫ sndHom _ _ = jetActionHom ρ N ∧
      r ≫ jetActionHom ρ N = sndHom _ _ := by
  obtain ⟨sh, h₁, h₂, h₃⟩ := exists_jetShear ρ N
  have : IsIso sh.hom.left := inferInstanceAs (IsIso ((Over.forget _).map sh.hom))
  have : IsIso sh.inv.left := inferInstanceAs (IsIso ((Over.forget _).map sh.inv))
  exact ⟨⟨sh.hom, inferInstance⟩, ⟨sh.inv, inferInstance⟩, SmoothSpace.hom_ext sh.hom_inv_id, h₁,
    SmoothSpace.hom_ext h₂, SmoothSpace.hom_ext h₃⟩

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

omit [Algebra.Smooth k H] in
/-- **Inverse image along the projection from a smooth connected product is full.** -/
theorem surjective_map_snd_pullback [CharZero k] {C : Type u} [CommRing C] [Algebra k C]
    [Algebra.Smooth k C] [IsDomain C] (ε : C →ₐ[k] k) {Z : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth (baseOver k C ⨯ ρ.latticeAmbient N k).hom]
    (e : Z ≅ baseOver k C ⨯ ρ.latticeAmbient N k) {g : Z ⟶ ρ.latticeAmbient N k}
    (hg : e.hom ≫ prod.snd = g)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') :
    Function.Surjective ((transferBimodule g).sheafTensorOnSheaves.map :
      (M ⟶ M') → (transferPullback g M ⟶ transferPullback g M')) := by
  have := ρ.smooth_latticeAmbient_of_smooth N C
  have h := surjective_map_projection_of_smooth ρ N ε hM hM'
  refine surjective_map_transferPullback_iso_comp ?e _ ?_ h
  case e => exact e ≪≫ (familyProductIso ρ N C).symm
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, familyProductIso_inv_projection, hg]

variable [IsAlgClosed k] [CharZero k] [IsDomain H]
  {K : (ambientSpace ρ N).Modules}

/-- **The invariance of a module, with the product of the jets and the cocycle.** -/
theorem exists_jetInvariance_cocycle
    (hK : isQuasicoherentDModule (ρ.latticeAmbient N k) K)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) K)
    (α : ((jetSpace k H N).prod (jetSpace k H N)).prod (ambientSpace ρ N) ⟶
      (jetSpace k H N).prod ((jetSpace k H N).prod (ambientSpace ρ N)))
    (hα : α.map = (Limits.prod.associator _ _ _).hom) :
    ∃ (μ : (jetSpace k H N).prod (jetSpace k H N) ⟶ jetSpace k H N)
      (i : ((smoothPullbackSystem k).pull (jetActionHom ρ N)).obj K ≅
        ((smoothPullbackSystem k).pull (sndHom (jetSpace k H N) (ambientSpace ρ N))).obj K)
      (A B P : ((jetSpace k H N).prod (jetSpace k H N)).prod (ambientSpace ρ N) ⟶ ambientSpace ρ N)
      (hma : SmoothSpace.prodMap μ (𝟙 _) ≫ jetActionHom ρ N = A)
      (hmp : SmoothSpace.prodMap μ (𝟙 _) ≫ sndHom _ _ = P)
      (hna : (α ≫ SmoothSpace.prodMap (𝟙 _) (jetActionHom ρ N)) ≫ jetActionHom ρ N = A)
      (hnp : (α ≫ SmoothSpace.prodMap (𝟙 _) (jetActionHom ρ N)) ≫ sndHom _ _ = B)
      (hqa : (α ≫ sndHom _ _) ≫ jetActionHom ρ N = B) (hqp : (α ≫ sndHom _ _) ≫ sndHom _ _ = P),
      (smoothPullbackSystem k).pulledHom (SmoothSpace.prodMap μ (𝟙 _)) hma hmp i.hom =
        (smoothPullbackSystem k).pulledHom (α ≫ SmoothSpace.prodMap (𝟙 _) (jetActionHom ρ N))
            hna hnp i.hom ≫
          (smoothPullbackSystem k).pulledHom (α ≫ sndHom _ _) hqa hqp i.hom ∧
      ∀ f : K ⟶ K, ((smoothPullbackSystem k).pull (jetActionHom ρ N)).map f ≫ i.hom =
        i.hom ≫ ((smoothPullbackSystem k).pull (sndHom _ _)).map f := zeta% clean% by
  obtain ⟨μ, s, s₂, hμ, hlaw, hsa, hsp, hm, hn, hq⟩ := exists_jetProduct ρ N
  obtain ⟨θ, -⟩ := exists_natural_invariance_ambient ρ N
  have := JetAlgebra.smooth k H (2 * N)
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := ρ.smooth_latticeAmbient_jets N
  let e := familyProductIso ρ N (JetAlgebra k H (2 * N))
  -- the isomorphism on the product
  have : Smooth ((jetSpace k H N).prod (ambientSpace ρ N)).toOver.hom :=
    ((jetSpace k H N).prod (ambientSpace ρ N)).smooth
  have i₀ : (transferBimodule (jetAction ρ N)).sheafTensorOnSheaves.obj K ≅
      (transferBimodule (prod.snd : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯
        ρ.latticeAmbient N k ⟶ _)).sheafTensorOnSheaves.obj K :=
    (transferPullbackCompareIso e.inv (ρ.ambientAction N) rfl).app K ≪≫
      (transferBimodule e.inv).sheafTensorOnSheaves.mapIso (θ K hK hinv) ≪≫
        ((transferPullbackCompareIso e.inv (ρ.ambientProjection N _)
          (familyProductIso_inv_projection ρ N _)).app K).symm
  let μ' : (jetSpace k H N).prod (jetSpace k H N) ⟶ jetSpace k H N := ⟨μ, hμ⟩
  let m := SmoothSpace.prodMap μ' (𝟙 (ambientSpace ρ N))
  let n := α ≫ SmoothSpace.prodMap (𝟙 (jetSpace k H N)) (jetActionHom ρ N)
  let q := α ≫ sndHom (jetSpace k H N) ((jetSpace k H N).prod (ambientSpace ρ N))
  have hna : n ≫ jetActionHom ρ N = m ≫ jetActionHom ρ N :=
    SmoothSpace.hom_ext (by simpa [n, m, μ', hα] using hlaw)
  have hqa : q ≫ jetActionHom ρ N = n ≫ sndHom _ _ := SmoothSpace.hom_ext (by simp [q, n])
  have hqp : q ≫ sndHom _ _ = m ≫ sndHom _ _ := SmoothSpace.hom_ext (by
    simp [q, m, hα]
    erw [prod.lift_snd_assoc, prod.lift_snd])
  have hm' : s₂ ≫ m.map = s := by simpa [m, μ'] using hm
  have hn' : s₂ ≫ n.map = s := by simpa [n, hα] using hn
  have hq' : s₂ ≫ q.map = s := by simpa [q, hα] using hq
  have hfull : Function.Surjective (((smoothPullbackSystem k).pull
      (sndHom (jetSpace k H N) (ambientSpace ρ N))).map : (K ⟶ K) → _) :=
    surjective_map_of_heq (surjective_map_snd_pullback ρ N
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) (Iso.refl _) (Category.id_comp _) hK hK)
      rfl rfl .rfl .rfl .rfl .rfl .rfl
  have hfull₂ : Function.Surjective (((smoothPullbackSystem k).pull
      (m ≫ sndHom (jetSpace k H N) (ambientSpace ρ N))).map : (K ⟶ K) → _) := by
    have := isDomain_tensorProduct (k := k) (JetAlgebra k H (2 * N)) (JetAlgebra k H (2 * N))
    have : Algebra.Smooth k (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) :=
      Algebra.Smooth.comp k (JetAlgebra k H (2 * N)) _
    let π := @asIso _ _ _ _ _
      (isIso_lift_baseMap_include (k := k) (JetAlgebra k H (2 * N)) (JetAlgebra k H (2 * N)))
    let ε := Algebra.TensorProduct.productMap (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
    have : Smooth ((baseOver k (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))) ⨯
        ρ.latticeAmbient N k).hom :=
      (SmoothSpace.prod ⟨_, smooth_baseOver_of_smooth
        (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))⟩ (ambientSpace ρ N)).smooth
    have : Smooth (((jetSpace k H N).prod (jetSpace k H N)).prod (ambientSpace ρ N)).toOver.hom :=
      (((jetSpace k H N).prod (jetSpace k H N)).prod (ambientSpace ρ N)).smooth
    refine surjective_map_of_heq (surjective_map_snd_pullback ρ N ε
      (Z := (((jetSpace k H N).prod (jetSpace k H N)).prod (ambientSpace ρ N)).toOver)
      (prod.mapIso π.symm (Iso.refl _)) ?_ hK hK) rfl rfl .rfl .rfl .rfl .rfl .rfl
    simp [m]
  obtain ⟨i, hi, hnat⟩ := exists_iso_cocycle (m := m) (n := n) (q := q) rfl hna rfl hqa hqp rfl
    s hsa hsp s₂ hm' hn' hq' i₀ hfull hfull₂
  exact ⟨μ', i, _, _, _, rfl, rfl, hna, rfl, hqa, hqp, hi, hnat⟩

end SatakePackage.LanglandsSatake

end
