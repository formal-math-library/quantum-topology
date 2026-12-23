import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeClasses
import Canon.Lemmas.MainEquivalence.CurveClasses.Degrees
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreesAlong
import Canon.Lemmas.MainEquivalence.CurveClasses.EqualDegrees
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.Groups.SemisimpleCoroots

/-!
# Classes of bundles along isogenies

Let an isogeny of connected reductive groups be given, and let the first one be semisimple. Two of
its bundles on a curve are of one class if their images are isomorphic: the degrees of the images
are those of the bundles, and they differ by a sum of coroots, which the isogeny matches.

## Main result

* `SatakeTheory.MainEquivalence.sameClass_of_bundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
  LanglandsStatement LanglandsSpectral _root_.MainEquivalence AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂}
  (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)

include hd₁ hd₂ hd in
/-- **Bundles with isomorphic images under an isogeny** are of one class. -/
theorem sameClass_of_bundle [LieAlgebra.IsKilling k (PointDerivation k Hd₂)] {a b : Reduction φd X}
    (ha : IsClosedPoint a.small) (hb : IsClosedPoint b.small) (m : a.bundle ⟶ b.bundle) :
    a.small.toBunPoint.SameClass b.small.toBunPoint := by
  obtain ⟨J₁, _, C₁, b₁, F₁, ht₁, -, hs₁, hred₁, -, hl₁, -, -, hb₁, hp₁⟩ :=
    Pd₁.exists_cellDatum hd₁
  obtain ⟨J₂, _, C₂, b₂, -, ht₂, -, -, hred₂, -, -, -, -, hb₂, hp₂⟩ := Pd₂.exists_cellDatum hd₂
  set F : Module.Dual ℤ Λ₁ →+ Module.Dual ℤ Λ₂ := f.toIntLinearMap.dualMap.toAddMonoidHom
  have hf (x) : C₂.torus (φd x) = AddMonoidAlgebra.mapDomainBialgHom k F (C₁.torus x) := by
    rw [ht₁, ht₂]
    exact hd.torus_apply x
  have hr (i) (hi : b₁.IsPos i) : ∃ j, b₂.IsPos j ∧ C₂.P.root j = F (C₁.P.root i) :=
    hp₂.le (hd.image_positiveRoots hd₂ hd₁ ▸ Set.mem_image_of_mem F (hp₁.ge ⟨i, hi, rfl⟩))
  have key (c : Reduction φd X) (hc : IsClosedPoint c.small) :
      ∃ (T' : SchemeTorsor (hopfGroup k Hd₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
        (T : SchemeTorsor (hopfGroup k Hd₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
        (d : Module.Dual ℤ Λ₂ →+ ℤ), Nonempty (c.small.toBunPoint ⟶ ⟨.of k k, T'⟩) ∧
          Nonempty (c.bundle.toBunPoint ⟶ ⟨.of k k, T⟩) ∧ IsDegree b₂ T' d ∧
            IsDegree b₁ T (d.comp F) := by
    let i : c.small.toBunPoint.algebra ⟶ .of k k :=
      CommAlgCat.ofHom (AlgEquiv.ofBijective (Algebra.ofId k _) hc).symm.toAlgHom
    let g := X ◁ (algSpec (.of k)).map i.op
    obtain ⟨d, h⟩ := exists_isDegree (c.torsor.pullback g) b₂ hd₂
    exact ⟨_, _, d, ⟨⟨i, .ofPullback _ _⟩⟩, ⟨⟨i, .ofPullback _ _⟩⟩, h,
      h.along (ht₁ ▸ F₁) hl₁ hf hr (c.map.pullback g)⟩
  obtain ⟨T', T, d, ⟨p'⟩, ⟨p⟩, h', h⟩ := key a ha
  obtain ⟨S', S, e, ⟨q'⟩, ⟨q⟩, g', g⟩ := key b hb
  have hk : Function.Bijective (algebraMap k (CommAlgCat.of k k)) := Function.bijective_id
  let q₀ := m.toBunHom ≫ q
  have hq : p.map = q₀.map := CommAlgCat.hom_ext (AlgHom.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := ha.2 x
    exact (p.map.hom.commutes r).trans (q₀.map.hom.commutes r).symm)
  have hF (j) : ∃ i, (C₁.P.coroot' j).toAddMonoidHom = (C₂.P.coroot' i).toAddMonoidHom.comp F := by
    have hj : C₁.P.root j ∈ Pd₁.roots := hb₁.range_root ▸ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hb₂.range_root.ge ((hd.mem_roots_iff hd₂ hd₁).2 hj)
    exact ⟨i, (hb₁.isCoroot j).unique Pd₁.toBorelTorus
      (hd.isCoroot_comp hj (hi ▸ hb₂.isCoroot i))⟩
  let G : (Module.Dual ℤ Λ₂ →+ ℤ) →+ Module.Dual ℤ Λ₁ →+ ℤ := AddMonoidHom.compHom.flip F
  have hde : d - e ∈ AddSubgroup.closure (Set.range fun i ↦ (C₂.P.coroot' i).toAddMonoidHom) := by
    have h₀ := h.sub_mem hs₁ (g.of_mapOver (p.torsor.lift q₀.torsor (𝟙 _) (by
      rw [hq, Category.id_comp])))
    have hG : Set.range (fun i ↦ (C₁.P.coroot' i).toAddMonoidHom) ⊆
        G '' Set.range fun i ↦ (C₂.P.coroot' i).toAddMonoidHom := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hF j
      exact ⟨_, ⟨i, rfl⟩, hi.symm⟩
    have h₁ := AddSubgroup.closure_mono hG h₀
    rw [← AddMonoidHom.map_closure] at h₁
    obtain ⟨x, hx, hx'⟩ := h₁
    exact hd.injective_comp (hx'.trans (map_sub G d e).symm) ▸ hx
  have hN : (AddSubgroup.closure
      (Set.range fun i ↦ (C₂.P.coroot' i).toAddMonoidHom)).FiniteIndex := by
    have := finiteIndex_closure_isCoroot hd₂ Pd₂.toBorelTorus
    refine AddSubgroup.finiteIndex_of_le (H := AddSubgroup.closure
      {c | ∃ β ∈ Pd₂.simpleRoots, Pd₂.IsCoroot β c}) (AddSubgroup.closure_mono ?_)
    rintro c ⟨β, hβ, hc⟩
    obtain ⟨i, -, rfl⟩ := hb₂.image_support.ge hβ
    exact ⟨i, (hb₂.isCoroot i).unique Pd₂.toBorelTorus hc⟩
  exact ((BunPoint.joined_of_hom ha hk p').sameClass.trans (h'.joined g' hN hde).sameClass).trans
    (BunPoint.joined_of_hom hb hk q').sameClass.symm

end SatakeTheory.MainEquivalence

end
