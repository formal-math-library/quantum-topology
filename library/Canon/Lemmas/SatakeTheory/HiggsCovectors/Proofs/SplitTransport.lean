import Canon.Lemmas.DerivedGeometry.Covectors.Isomorphism
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GerbeReduction
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.GerbeExtensions
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.TransitionForms
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitBundle

/-!
# Split covectors of the gerbe of square roots

A covector over the constants of the gerbe of square roots is split at a bundle with fixed torus
bundle if the covector of the stack of bundles is, at this bundle over the base field.  Reductions
to the opposite Borel subgroup, sections over the torus bundle, and the vanishing of covectors are
carried along isomorphisms of bundles.

## Main results

* `SatakeTheory.MainEquivalence.familyValue_eq_zero_of_vanishesAlong`: deformations over the dual
  numbers give all families.
* `SatakeTheory.MainEquivalence.IsSplit.exists_of_iso`: isomorphisms of bundles.
* `SatakeTheory.MainEquivalence.IsConstantCovectorOf.isSplitAt`: the gerbe of square roots.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open AlgebraicGeometry.SchemeTorsor
open HopfAlgebra.BorelTorus ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open LanglandsStatement.BunUnipotentPoint (ofField)
open LanglandsSpectral (TorsorMapAlong)

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup X} {z z' : BunUnipotentPoint P X F}

/-- The map of the fixed torus bundles over the bases of two points. -/
def torusMap (b : z' ⟶ z) :
    MapOver (X ◁ testHom b.borel.map) z.torusTorsor z'.torusTorsor :=
  (MapOver.ofPullback F (fst X _)).lift (MapOver.ofPullback F (fst X _)) _ (whiskerLeft_fst _ _)

theorem torusMap_comp (b : z' ⟶ z) : (torusMap b).hom ≫ (MapOver.ofPullback F (fst X _)).hom =
    (MapOver.ofPullback F (fst X _)).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- **Torus sections** of isomorphic bundles. -/
theorem IsTorusSection.of_iso (f : z ⟶ z') (b : z' ⟶ z) (h : f ≫ b = 𝟙 z)
    {s : z'.torusTorsor.tot ⟶ z'.borel.torsor.tot} (hs : IsTorusSection s) :
    IsTorusSection (z := z) ((torusMap b).hom ≫ s ≫ f.borel.torsor.hom) where
  comp_toFixed := by
    rw [Category.assoc, Category.assoc, f.hom_toFixed, hs.comp_toFixed, torusMap_comp]
  comp_proj := by
    have hw : (X ◁ testHom b.borel.map) ≫ X ◁ testHom f.borel.map = 𝟙 _ := by
      have h' : f.borel.map ≫ b.borel.map = 𝟙 _ := congrArg (fun g : Hom z z => g.borel.map) h
      rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, h',
        PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
    have h₁ := f.borel.torsor.isPullback.w
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hs.comp_proj,
      reassoc_of% (torusMap b).isPullback.w]
    exact (congrArg (_ ≫ ·) hw).trans (Category.comp_id _)
  act_comp := by
    rw [reassoc_of% (torusMap b).act_hom, reassoc_of% hs.act_comp, f.borel.torsor.act_hom]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, lift_snd]

/-- Bundles over an algebra isomorphic to the base field are bundles over the base field. -/
theorem exists_ofField (hz : Function.Bijective (algebraMap k z.borel.algebra)) :
    ∃ (E : SchemeTorsor P.borelGroup (X ⊗ testScheme (.of k k))) (v : E.tot ⟶ F.tot)
      (hv : InducesTorusTorsor (fst X _) E F v)
      (G : SchemeTorsor P.ambientGroup (X ⊗ testScheme (.of k k))) (w : E.tot ⟶ G.tot)
      (hw : InducesGroupTorsor (𝟙 _) E G w), Nonempty (z ≅ ofField hv hw) := by
  let φ : z.borel.algebra ≅ .of k k :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k _) hz).symm
  obtain ⟨z', f, hf⟩ := z.exists_lift φ.hom
  have := isStronglyCocartesian f
  have : IsIso ((toAlgebra P X F).map f) := by
    rw [IsHomLift.fac' (toAlgebra P X F) φ.hom f]
    infer_instance
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (toAlgebra P X F)
    ((toAlgebra P X F).map f) f
  have h := IsHomLift.codomain_eq (toAlgebra P X F) φ.hom f
  obtain ⟨⟨R, E⟩, v, hv, G, w, hw⟩ := z'
  obtain rfl : R = .of k k := h
  exact ⟨E, v, hv, G, w, hw, ⟨asIso f⟩⟩

end LanglandsStatement.BunUnipotentPoint

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} {R S A : CommAlgCat.{u} k}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E)}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {q : TorsorMapAlong π Z E}

/-- A covector that vanishes on the deformations of a reduction over the dual numbers vanishes on
the tangent vectors of all families with a reduction. -/
theorem familyValue_eq_zero_of_vanishesAlong (h : VanishesAlong η q)
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme A)} {r : A ⟶ R}
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom r) Z W) (n : MapOver (X ◁ testHom r) E N)
    (hmn : q.hom ≫ n.hom = m.hom ≫ w.hom) (D : tangentVectors r.hom) : familyValue η n D = 0 := by
  obtain ⟨d, hd, rfl⟩ := exists_dualTangent_eq D
  have hwd : (X ◁ testHom (dualπ R)) ≫ X ◁ testHom d = X ◁ testHom r := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, hd]
  let N' := MapOver.ofPullback N (X ◁ testHom d)
  let W' := MapOver.ofPullback W (X ◁ testHom d)
  have hw := w.pullback_hom_pullbackFst (X ◁ testHom d)
  rw [← deformationValue_eq η (N'.lift n _ hwd) d N' hd (MapOver.lift_hom_fst N' n _ hwd)]
  refine h (w.pullback _) (W'.lift m _ hwd) _ (N'.isPullback.hom_ext ?_ ?_)
  · rw [Category.assoc, MapOver.lift_hom_fst, Category.assoc, ← hw, MapOver.lift_hom_fst_assoc, hmn]
  · rw [Category.assoc, (N'.lift n _ hwd).isPullback.w, reassoc_of% q.hom_proj, Category.assoc,
      (w.pullback _).hom_proj, (W'.lift m _ hwd).isPullback.w]

/-- **Reductions along an isomorphism** of bundles. -/
theorem exists_vanishesAlong {B : CommAlgCat.{u} k}
    {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme B)}
    {θ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint B E')}
    {γ : R ⟶ B} {γ' : B ⟶ R} (c : MapOver (X ◁ testHom γ) E' E) (c' : MapOver (X ◁ testHom γ') E E')
    (hγ : γ ≫ γ' = 𝟙 R) (hγ' : γ' ≫ γ = 𝟙 B) (hc : c.hom ≫ c'.hom = 𝟙 _)
    (hη : η.IsExtension (bunHom γ c) θ) (h : VanishesAlong η q) :
    ∃ (Z' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme B))
      (q' : TorsorMapAlong π Z' E') (n : MapOver (X ◁ testHom γ) Z' Z),
        q'.hom ≫ c.hom = n.hom ≫ q.hom ∧ VanishesAlong θ q' := by
  let n := MapOver.ofPullback Z (X ◁ testHom γ)
  obtain ⟨q', hq'⟩ := exists_torsorMapAlong (π := π) (Category.comp_id _)
    (q.hom_proj.trans (Category.comp_id _).symm) q.act_hom n c
  refine ⟨_, q', n, hq', fun N W w m p hm => ?_⟩
  let i := n.lift (MapOver.idMap Z rfl) (X ◁ testHom γ')
    (by rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, hγ,
      PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id])
  have hi : i.hom ≫ n.hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  have hr : (X ◁ testHom γ') ≫ X ◁ testHom (dualπ B) = X ◁ testHom (dualπ B ≫ γ') := by
    rw [← MonoidalCategory.whiskerLeft_comp, PuncturedDiscData.testHom_comp]
  have hq : q.hom ≫ c'.hom = i.hom ≫ q'.hom := by
    rw [← Category.comp_id q'.hom, ← hc, reassoc_of% hq', reassoc_of% hi]
  let D : tangentVectors (dualπ B).hom := dualTangent (𝟙 _) (Category.id_comp _)
  let D' : tangentVectors (dualπ B ≫ γ').hom :=
    ⟨γ'.hom.toLinearMap ∘ₗ D.1, fun a b => by simp [D.2 a b]⟩
  have h₀ := familyValue_eq_zero_of_vanishesAlong h w (i.compOver m hr) (c'.compOver p hr) (by
    change q.hom ≫ c'.hom ≫ p.hom = (i.hom ≫ m.hom) ≫ w.hom
    rw [reassoc_of% hq, hm, Category.assoc]) D'
  have hg : bunHom (dualπ B ≫ γ') (c'.compOver p hr) ≫ bunHom γ c = bunHom (dualπ B) p := by
    refine BunPoint.Hom.ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg _ hγ').trans (Category.comp_id _))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.hom) hc).trans (Category.id_comp _))
  refine (θ.toFun_congr hg.symm (D' := ⟨D.1, hg ▸ D.2⟩) rfl).trans ((hη _ D' _ fun a => ?_).trans
    ((congrArg _ h₀).trans (map_zero _)))
  exact (congrArg (fun f => f.hom (D.1 a)) hγ').symm

/-- A covector of the gerbe of square roots vanishes on the deformations of a reduction if the
covector of the stack of bundles does over the dual numbers. -/
theorem vanishesOnDeformations_of_vanishesAlong
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {y : (squareRootGerbe L).obj}
    {θ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k))))
      (bunPoint (BunPoint.algebra y.point) (BunPoint.torsor y.point))}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ testScheme (BunPoint.algebra y.point))}
    {q : TorsorMapAlong π Z (BunPoint.torsor y.point)} (h : VanishesAlong θ q) :
    VanishesOnDeformations (θ.pullback (squareRootGerbeProj L) (x := y)) q :=
  fun _ p _ w m hm D =>
    familyValue_eq_zero_of_vanishesAlong h w m (BunPoint.Hom.torsor p.point) hm D

section Split

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X} {z z' : BunUnipotentPoint P X F}

/-- **Split covectors along isomorphisms** of bundles. -/
theorem IsSplit.exists_of_iso {η : Covector (X := bunStack X P.ambientGroup) z'.groupPoint}
    (h : IsSplit η) {f : z ⟶ z'} {b : z' ⟶ z} (hfb : f ≫ b = 𝟙 z) (hbf : b ≫ f = 𝟙 z')
    {E' : SchemeTorsor P.ambientGroup (X ⊗ testScheme A)} {μ : z.borel.algebra ⟶ A}
    {μ' : A ⟶ z.borel.algebra} (m : MapOver (X ◁ testHom μ) E' z.group)
    (m' : MapOver (X ◁ testHom μ') z.group E') (hμ : μ ≫ μ' = 𝟙 _) (hμ' : μ' ≫ μ = 𝟙 A)
    (hm : m.hom ≫ m'.hom = 𝟙 _) {θ : Covector (X := bunStack X P.ambientGroup) (bunPoint A E')}
    (hη : η.IsExtension (b.group ≫ BunPoint.Hom.mk (k := CommRingCat.of k)
      (A := z.groupPoint) (C := ⟨A, E'⟩) μ m) θ) :
    ∃ (Q : BorelTorus k H Λ) (Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme A))
      (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z E')
      (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) (s' : z.torusTorsor.tot ⟶ Z.tot),
      Q.torus = P.torus ∧ (∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) ∧
        BunUnipotentPoint.IsTorusSection s ∧ s ≫ z.toGroup = s' ≫ q.hom ≫ m.hom ∧
          VanishesAlong θ q := by
  obtain ⟨Q, Z, q, s, s', hQ, hQ', hs, hss, hv⟩ := h
  have h₁ : f.group.map ≫ b.group.map = 𝟙 _ :=
    congrArg (fun g : BunUnipotentPoint.Hom z z => g.group.map) hfb
  have h₂ : b.group.map ≫ f.group.map = 𝟙 _ :=
    congrArg (fun g : BunUnipotentPoint.Hom z' z' => g.group.map) hbf
  have h₃ : b.group.torsor.hom ≫ f.group.torsor.hom = 𝟙 _ :=
    congrArg (fun g : BunUnipotentPoint.Hom z z => g.group.torsor.hom) hfb
  have hX {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
      (X ◁ testHom g) ≫ X ◁ testHom f = X ◁ testHom (f ≫ g) := by
    rw [← MonoidalCategory.whiskerLeft_comp, PuncturedDiscData.testHom_comp]
  let c : MapOver (X ◁ testHom (b.group.map ≫ μ)) E' z'.group := m.compOver b.group.torsor (hX _ _)
  let c' : MapOver (X ◁ testHom (μ' ≫ f.group.map)) z'.group E' :=
    f.group.torsor.compOver m' (hX _ _)
  obtain ⟨Z', q', n, hn, hv'⟩ := exists_vanishesAlong c c'
    (by rw [Category.assoc, reassoc_of% hμ, h₂]) (by rw [Category.assoc, reassoc_of% h₁, hμ'])
    (by
      change (m.hom ≫ b.group.torsor.hom) ≫ f.group.torsor.hom ≫ m'.hom = 𝟙 _
      rw [Category.assoc, reassoc_of% h₃, hm]) hη hv
  have hZ : s' ≫ Z.proj = z'.torusTorsor.proj := by
    rw [← q.hom_proj, ← reassoc_of% hss, ← hs.comp_proj, z'.inducesGroup.comp_proj,
      Category.comp_id]
  let t := n.isPullback.lift ((BunUnipotentPoint.torusMap b).hom ≫ s')
    (z.torusTorsor.proj ≫ X ◁ testHom μ') (by
      rw [Category.assoc, hZ, (BunUnipotentPoint.torusMap b).isPullback.w, Category.assoc, hX,
        Category.assoc, hμ, Category.comp_id, b.group_map])
  have ht : t ≫ n.hom = _ := n.isPullback.lift_fst _ _ _
  have hn' : q'.hom ≫ m.hom = n.hom ≫ q.hom ≫ f.group.torsor.hom := by
    rw [← reassoc_of% hn]
    exact congrArg (q'.hom ≫ ·) ((Category.comp_id _).symm.trans
      ((congrArg (m.hom ≫ ·) h₃.symm).trans (Category.assoc _ _ _).symm))
  refine ⟨Q, Z', q', _, t, hQ, hQ', hs.of_iso f b hfb, ?_, hv'⟩
  rw [hn', reassoc_of% ht, ← reassoc_of% hss, Category.assoc, Category.assoc, f.hom_toGroup]

end Split

/-- **Covectors over the constants are split** if those of the stack of bundles are, over the base
field. -/
theorem IsConstantCovectorOf.isSplitAt {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : Over (Spec (CommRingCat.of k))}
    {L : StackLine (bunStack X (hopfGroup k H))} {M : HoHalfTwisted L} {K : Type u} [CommRing K]
    [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj M)}
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {F : SchemeTorsor P.torusGroup X}
    {ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    {V : ModuleCat.{u} k} [Module.Invertible k V]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
      (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))
    {y : (squareRootGerbe L).obj} {ζ : Covector y} (hζ : IsConstantCovectorOf α ζ)
    {z : BunUnipotentPoint P X F} (m : (rootSection _ i).obj z ⟶ y) (hm : IsIso m)
    (hψ : ∀ ⦃t : BunUnipotentPoint P X F⦄ (g : t ⟶ z)
      (D : tangentVectors ((squareRootGerbe L).p.map ((rootSection _ i).map g ≫ m)).hom),
      ζ.toFun ((rootSection _ i).map g ≫ m) D = D.1 ((eqToHom ((ψ.w_obj t).trans
        ((rootSection (bunUnipotentToBunGroup P X F) i).w_obj t).symm)).hom
          (affineLine.coord k (ψ.obj t))))
    (h : ∀ {T : SchemeTorsor P.borelGroup (X ⊗ testScheme (.of k k))} {v : T.tot ⟶ F.tot}
      (hv : InducesTorusTorsor (fst X _) T F v)
      {E : SchemeTorsor P.ambientGroup (X ⊗ testScheme (.of k k))} {u : T.tot ⟶ E.tot}
      (hu : InducesGroupTorsor (𝟙 _) T E u)
      {η : Covector (X := bunStack X P.ambientGroup) (ofField hv hu).groupPoint},
        IsBunCovectorOf α (E := E) η →
        (∀ ⦃t : BunUnipotentPoint P X F⦄ (g : t ⟶ ofField hv hu)
          (δ : tangentVectors ((bunStack X P.ambientGroup).p.map g.group).hom),
            η.toFun g.group δ = δ.1 (lineValue ψ t)) → IsSplit η) :
    IsSplitAt ζ i m := by
  obtain ⟨hy, y₁, n, ζ₁, hn, hζ₁⟩ := hζ
  have hk : IsField ((squareRootGerbe L).p.obj y) :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) hy).symm.toMulEquiv.isField (Field.toIsField k)
  obtain ⟨θ, rfl⟩ := exists_pullback_eq (x := y) hk ζ
  obtain ⟨θ₁, rfl⟩ := exists_pullback_eq (x := y₁) hζ₁.1 ζ₁
  let μ : z.groupPoint ≅ y.point := (squareRootGerbeProj L).toFunctor.mapIso (asIso m)
  have hz : Function.Bijective (algebraMap k z.borel.algebra) := by
    let e := CommAlgCat.algEquivOfIso ((bunStack X (hopfGroup k H)).p.mapIso μ)
    have he : e ∘ algebraMap k z.borel.algebra = algebraMap k _ := funext e.commutes
    exact (e.bijective.of_comp_iff' _).1 (he ▸ hy)
  obtain ⟨T, v, hv, E, u, hu, ⟨f⟩⟩ := BunUnipotentPoint.exists_ofField hz
  let e : (ofField hv hu).groupPoint ≅ y.point :=
    (bunUnipotentToBunGroup P X F).toFunctor.mapIso f.symm ≪≫ μ
  obtain ⟨η, hη⟩ := Covector.exists_isExtension_of_iso (X := bunStack X (hopfGroup k H)) e θ
  have h₁ : IsBunCovectorOf α (E := E) η := by
    have hinj {a b : (bunStack X (hopfGroup k H)).obj} (g : a ⟶ b)
        (ha : IsField ((bunStack X (hopfGroup k H)).p.obj a))
        (hb : IsField ((bunStack X (hopfGroup k H)).p.obj b)) :
        Function.Injective ((bunStack X (hopfGroup k H)).p.map g).hom := by
      let _ := ha.toField
      let _ := hb.toField
      exact ((bunStack X (hopfGroup k H)).p.map g).hom.toRingHom.injective
    let _ := hk.toField
    have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj y.point) :=
      inferInstanceAs (IsLocalRing ((squareRootGerbe L).p.obj y))
    exact ⟨y₁, _, θ₁, hinj _ (Field.toIsField k) hζ₁.1,
      hη.comp (isExtension_of_pullback (x := y) (y := y₁) hn), hζ₁⟩
  obtain ⟨Q, Z, q, s, s', hQ, hQ', hs, hs', hv⟩ := (h hv hu h₁ fun t g => hη.toFun_eq_of_iso
    (g := g.group) (a := lineValue ψ t) fun D => hψ (g ≫ f.inv) D).exists_of_iso
      f.hom_inv_id f.inv_hom_id (BunPoint.Hom.torsor μ.hom) (BunPoint.Hom.torsor μ.inv)
        (congrArg BunPoint.Hom.map μ.hom_inv_id) (congrArg BunPoint.Hom.map μ.inv_hom_id)
        (congrArg (fun g : BunPoint.Hom y.point y.point => g.torsor.hom) μ.inv_hom_id) hη
  exact ⟨Q, Z, q, s, s', hQ, hQ', hs, hs', vanishesOnDeformations_of_vanishesAlong hv⟩

end SatakeTheory.MainEquivalence

end
