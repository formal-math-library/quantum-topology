import Canon.MainEquivalence.KernelAutomorphisms

/-!
# Morphisms between points with the automorphisms that a morphism kills

Let `z : V → E` and `q : E → W` be morphisms of prestacks in groupoids whose composite is fully
faithful. Each morphism between points `z a` and `z b` is then the image of exactly one morphism of
`V`, followed by an automorphism that is trivial in `W`.

## Main results

* `DerivedGeometry.ClassicalPrestack.bijective_map_fromKernelAutomorphisms`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V E W : ClassicalPrestack k}
  {z : V.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : E.toBasedCategory ⥤ᵇ W.toBasedCategory}

/-- **Morphisms are those of the first prestack, followed by automorphisms that are trivial in the
last one.** -/
theorem bijective_map_fromKernelAutomorphisms
    (h : ∀ a b : V.obj, Function.Bijective fun f : a ⟶ b => q.map (z.map f))
    (a b : (withAutomorphisms (kernelAutomorphisms z q)).obj) :
    Function.Bijective ((fromKernelAutomorphisms z q).map : (a ⟶ b) → _) := by
  have hq {a b : V.obj} (f : a ⟶ b) (n : KernelAutomorphism z q b) :
      q.map (z.map f ≫ n.hom) = q.map (z.map f) := by
    rw [q.map_comp, n.map_hom, Category.comp_id]
  refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
  · have hfg : z.map f.point ≫ KernelAutomorphism.hom f.elem =
        z.map g.point ≫ KernelAutomorphism.hom g.elem := hfg
    have h₁ : f.point = g.point := (h _ _).1 ((hq f.point f.elem).symm.trans
      ((congrArg q.map hfg).trans (hq g.point g.elem)))
    refine AddedPoint.Hom.ext h₁ (KernelAutomorphism.ext (KernelAutomorphism.eq_of_comp_eq
      (z.map f.point) (KernelAutomorphism.map_eq_id f.elem)
        (KernelAutomorphism.map_eq_id g.elem) ?_))
    rw [hfg, h₁]
  · let φ' : z.obj a.point ⟶ z.obj b.point := φ
    obtain ⟨f, hf⟩ : ∃ f, q.map (z.map f) = q.map φ' := (h a.point b.point).2 (q.map φ')
    have hp {x y : E.obj} (g : x ⟶ y) : E.p.map g =
        eqToHom (q.w_obj x).symm ≫ W.p.map (q.map g) ≫ eqToHom (q.w_obj y) := by
      have h := Functor.congr_hom q.w g
      rw [Functor.comp_map] at h
      simp [h]
    have hpf : E.p.map φ' = E.p.map (z.map f) := by rw [hp, hp, ← hf]
    obtain ⟨m, ⟨hm, hm'⟩, -⟩ := E.existsUnique_factor (z.map f) φ' (𝟙 _) (by simp [hpf])
    have hqm : q.map m = 𝟙 _ := by
      refine KernelAutomorphism.eq_of_comp_eq (q.map (z.map f)) ?_ (W.p.map_id _) ?_
      · have h := Functor.congr_hom q.w m
        rw [hm] at h
        simpa using h
      · rw [← q.map_comp, hm', Category.comp_id, hf]
    exact ⟨⟨f, ⟨m, hqm⟩⟩, hm'⟩

end DerivedGeometry.ClassicalPrestack
