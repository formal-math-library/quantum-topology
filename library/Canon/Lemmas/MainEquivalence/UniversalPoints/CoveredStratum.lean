import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Slices
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.MainEquivalence.AddedAutomorphisms

/-!
# A stratum of a prestack with its automorphisms

Let `p : P → B` be a morphism of prestacks in groupoids that together with an open part of `B`
reaches all points, smooth locally. If a prestack covers the part of `P` over the complement of the
open part, then it covers this complement, also after automorphisms are added.

## Main result

* `SatakeTheory.MainEquivalence.coversLocus_of_toWithAutomorphisms`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {U : ObjectProperty B.obj}
  {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Isomorphisms of algebras are smooth and reach all primes. -/
theorem smooth_and_surjective_of_isIso {A A' : CommAlgCat.{u} k} (e : A ⟶ A') [IsIso e] :
    e.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap e.hom.toRingHom) :=
  ⟨.of_bijective (CommAlgCat.algEquivOfIso (asIso e)).bijective,
    (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso (asIso e)).toRingEquiv).symm.surjective⟩

/-- **The prestack with the automorphisms added covers the stratum**, the complement of an open
part. -/
theorem coversLocus_of_toWithAutomorphisms (hU : ∀ {x y : B.obj} (_ : x ⟶ y), U x → U y)
    (hz : CoversLocus z (p.obj ⁻¹' avoiding B {a | U a}))
    (hB : ∀ a : B.obj, IsReduced (B.p.obj a) → ∀ 𝔭 : PrimeSpectrum (B.p.obj a),
      ∃ (y : B.obj) (m : a ⟶ y), (B.p.map m).hom.toRingHom.Smooth ∧
        𝔭 ∈ Set.range (PrimeSpectrum.comap (B.p.map m).hom.toRingHom) ∧
        ((∃ x, U x ∧ Nonempty (x ⟶ y)) ∨ ∃ x : P.obj, Nonempty (p.obj x ⟶ y)))
    {N : M.obj ⥤ GrpCat.{u}} {Φ : (withAutomorphisms N).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : (toWithAutomorphisms N).comp Φ ≅ z.comp p) : CoversLocus Φ (avoiding B {a | U a}) where
  mem b hb c m hc := hz.mem b.point hb c (α.inv.toNatTrans.app b.point ≫ m) hc
  exists_smooth a ha hred 𝔭 := by
    obtain ⟨y, m, hm, ⟨q, rfl⟩, h⟩ := hB a hred 𝔭
    obtain ⟨x, ⟨n⟩⟩ := h.resolve_left fun ⟨x, hx, ⟨n⟩⟩ => ha y m q.nontrivial (hU n hx)
    obtain ⟨x', ⟨e⟩⟩ := mem_essImage_of_hom p n ⟨x, ⟨Iso.refl _⟩⟩
    obtain ⟨he, hq⟩ := smooth_and_surjective_of_isIso (B.p.map e.inv)
    obtain ⟨q, rfl⟩ := hq q
    have hx : IsReduced (B.p.obj (p.obj x')) := by
      algebraize [(B.p.map m ≫ B.p.map e.inv).hom.toRingHom]
      have : Algebra.Smooth (B.p.obj a) (B.p.obj (p.obj x')) := hm.comp he
      exact isReduced_of_smooth (B.p.obj a) _
    obtain ⟨b, m', hm', hr⟩ := hz.exists_smooth x' (fun c n' => ha c (m ≫ e.inv ≫ n'))
      (p.w_obj x' ▸ hx) (PrimeSpectrum.comap (eqToHom (p.w_obj x').symm).hom.toRingHom q)
    obtain ⟨hm', r, rfl⟩ := smooth_eqToHom_comp (p.w_obj x') (p.w_obj (z.obj b)).symm hm' hr
    let i : Φ.obj ⟨b⟩ ≅ p.obj (z.obj b) := ((BasedNatTrans.forgetful _ _).mapIso α).app b
    obtain ⟨hi, hr⟩ := smooth_and_surjective_of_isIso (B.p.map i.inv)
    obtain ⟨r, rfl⟩ := hr r
    have h : B.p.map (m ≫ e.inv ≫ p.map m' ≫ i.inv) = B.p.map m ≫ B.p.map e.inv ≫
        (eqToHom (p.w_obj x') ≫ P.p.map m' ≫ eqToHom (p.w_obj (z.obj b)).symm) ≫
          B.p.map i.inv := by
      rw [B.p.map_comp, B.p.map_comp, B.p.map_comp]
      exact congrArg (B.p.map m ≫ B.p.map e.inv ≫ · ≫ B.p.map i.inv) (Functor.congr_hom p.w m')
    exact ⟨⟨b⟩, m ≫ e.inv ≫ p.map m' ≫ i.inv, h ▸ hm.comp (he.comp (hm'.comp hi)), r,
      congrArg (fun f => PrimeSpectrum.comap f.hom.toRingHom r) h⟩

end SatakeTheory.MainEquivalence
