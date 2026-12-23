/-
Finitely many tensor structures on the identity functor of a multifusion category, up to
isomorphism.
-/
import Canon.Lemmas.Ocneanu.MonoidalGaugePoly
import Canon.Lemmas.Ocneanu.MonoidalGaugeTangent

/-!
# Finitely many tensor structures on the identity functor

On the identity functor of a multifusion category `C` over an algebraically closed field of
characteristic zero there are, up to rescaling by the natural automorphisms of the identity
functor, only finitely many tensor structures
(`TensorCat.Ocneanu.exists_finset_monoidal_gauge`): the tensor structures are points of the
zero set of the polynomial defect map on the finite-dimensional algebra of gauges, the units of
the finite-dimensional algebra of natural endomorphisms of the identity functor act on them,
and by infinitesimal rigidity (`TensorCat.Ocneanu.exists_end_of_linearised`) every tangent
vector at such a point is tangent to its orbit (`PolyMap.finite_orbits_of_tangent_surjective`).
This is Ocneanu rigidity for the identity functor (Etingof–Nikshych–Ostrik, Theorem 2.31).
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [IsMultifusion k C]

include k in
/-- **Finitely many tensor structures on the identity functor, as gauges.**  In a multifusion
category over an algebraically closed field of characteristic zero there is a finite set of
invertible monoidal gauges such that every invertible monoidal gauge is the rescaling of one of
them by a natural automorphism of the identity functor. -/
theorem exists_finset_monoidal_gauge :
    ∃ s : Finset (Gauge C), (∀ y ∈ s, IsUnit y ∧ y.IsMonoidal) ∧
      ∀ x : Gauge C, IsUnit x → x.IsMonoidal → ∃ y ∈ s, ∃ r : (End (𝟭 C))ˣ,
        rescaleAct ((r : End (𝟭 C)), ((r⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), y) = x := by
  classical
  have : Module.Finite k (Gauge C) := Gauge.finite k
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  have : Module.Finite k (End (𝟭 C)) := finite_end_id k
  have : Module.Finite k (MonoidalDefectSpace C) := inferInstance
  let Ξ : Set (Gauge C) := {x | IsUnit x ∧ x.IsMonoidal}
  choose dp hdp hdp' using exists_hasPolyDeriv_monoidalDefect k (C := C)
  choose da hda hda' using exists_hasPolyDeriv_rescaleAct k (C := C)
  obtain ⟨s, hs, hcov⟩ := PolyMap.finite_orbits_of_tangent_surjective (k := k)
    (monoidalDefect : Gauge C → MonoidalDefectSpace C) (isPolyMap_monoidalDefect k)
    (rescaleAct : End (𝟭 C) × End (𝟭 C) × Gauge C → Gauge C) (isPolyMap_rescaleAct k) Ξ
    (fun x hx => hx.2.monoidalDefect_eq_zero)
    (fun x _ => rescaleAct_one x)
    (fun u v x _ => rescaleAct_mul u v x)
    (fun u x hx => ⟨isUnit_rescaleAct u hx.1, hx.2.rescaleAct u⟩)
    dp (fun x _ => hdp x) da (fun x _ => hda x)
    (by
      rintro x ⟨hxu, hxm⟩ δ hδ
      obtain ⟨xu, rfl⟩ := hxu
      have h1 := (hdp' (xu : Gauge C) δ).1
      have h2 := (hdp' (xu : Gauge C) δ).2
      rw [hδ] at h1 h2
      obtain ⟨η, hηm, hηe⟩ := exists_end_of_linearised k xu hxm δ
        (fun a b c => by
          have := h1 a b c
          simp only [Prod.fst_zero, Pi.zero_apply] at this
          rw [eq_comm, sub_sub, sub_eq_zero] at this
          exact this)
        (fun a => by
          have := h2 a
          simp only [Prod.snd_zero, Pi.zero_apply] at this
          exact this.symm)
      refine ⟨η, Gauge.ext (funext fun X => funext fun Y => ?_) ?_⟩
      · rw [(hda' (xu : Gauge C) η).1, hηm]
      · rw [(hda' (xu : Gauge C) η).2, hηe])
  exact ⟨s, fun y hy => hs hy, fun x hxu hxm => hcov x ⟨hxu, hxm⟩⟩

end TensorCat.Ocneanu
