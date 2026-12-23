import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.MainEquivalence.Levels.RelativeCharts
import Canon.Lemmas.MainEquivalence.Levels.RootLifting

/-!
# Square roots of a line on thickenings

A square root of a line at the target of a square-zero thickening comes from one at the source.  So
the charts of the gerbe of square roots lie over charts of the prestack.

## Main results

* `LanglandsStatement.SquareRootPoint.hasInfinitesimalLifting_point`: the charts.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry

namespace LanglandsStatement

section Semilinear

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {N P : Type u} [AddCommGroup N]
  [Module R N] [Module.Invertible R N] [AddCommGroup P] [Module S P] [Module.Invertible S P]

/-- The kernel of a base change of an invertible module along a surjection. -/
theorem mem_ker_smul_top (hσ : Function.Surjective σ) {p : N →+ P}
    (hp : ∀ r x, p (r • x) = σ r • p x) (hspan : Submodule.span S (Set.range p) = ⊤) {x : N}
    (hx : p x = 0) : x ∈ RingHom.ker σ • (⊤ : Submodule R N) := by
  obtain ⟨h, ⟨-, hh⟩, -⟩ := existsUnique_semilinear_factor
    (τ := (RingHom.quotientKerEquivOfSurjective hσ).symm.toRingHom) p hp hspan
    (Submodule.mkQ (RingHom.ker σ • (⊤ : Submodule R N))).toAddMonoidHom fun r y => by
      have h : (RingHom.quotientKerEquivOfSurjective hσ).symm (σ r) =
          Ideal.Quotient.mk (RingHom.ker σ) r := (RingEquiv.symm_apply_eq _).2 rfl
      exact (congrArg (· • Submodule.Quotient.mk (p := RingHom.ker σ • (⊤ : Submodule R N)) y)
        h).symm
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (hh x).symm.trans ((congrArg h hx).trans (map_zero h))

end Semilinear

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **The points under the charts of the gerbe** of square roots are charts. -/
theorem SquareRootPoint.hasInfinitesimalLifting_point {w : SquareRootPoint L}
    [Algebra.FormallySmooth k (X.p.obj w.point)]
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) : X.HasInfinitesimalLifting w.point := by
  intro t t₀ p hp hz f
  obtain ⟨N₀, hN₀, sq₀, hs₀, m₀, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push w f
  let σ : X.p.obj t →+* X.p.obj t₀ := (X.p.map p).hom.toRingHom
  let a := Algebra.FormallySmooth.liftOfSurjective (X.p.map m₀.point).hom (X.p.map p).hom hp
    ((X.p.map p).hom.toRingHom.isNilpotent_ker hz)
  have ha : ∀ r, σ (a r) = (X.p.map m₀.point).hom r :=
    Algebra.FormallySmooth.liftOfSurjective_apply (X.p.map m₀.point).hom (X.p.map p).hom hp
      ((X.p.map p).hom.toRingHom.isNilpotent_ker hz)
  let _ : Algebra (X.p.obj w.point) (X.p.obj t) := a.toRingHom.toAlgebra
  let N := X.p.obj t ⊗[X.p.obj w.point] w.root
  let j : w.root →+ N := (TensorProduct.mk (X.p.obj w.point) (X.p.obj t) w.root 1).toAddMonoidHom
  have hj (r : X.p.obj w.point) (x : w.root) : j (r • x) = a r • j x := by
    change (1 : X.p.obj t) ⊗ₜ[X.p.obj w.point] (r • x) = a r • (1 ⊗ₜ x)
    rw [tmul_smul, smul_tmul', smul_tmul']
    rfl
  have hjs : Submodule.span (X.p.obj t) (Set.range j) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul s x =>
      have : (s ⊗ₜ[X.p.obj w.point] x : N) = s • j x := by simp [j, N, smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | add u v hu hv => exact Submodule.add_mem _ hu hv
  obtain ⟨q, ⟨hq, hqj⟩, -⟩ := existsUnique_semilinear_factor (σ := a.toRingHom) (τ := σ) j hj hjs
    m₀.root fun r x => (m₀.root_smul r x).trans (congrArg (· • m₀.root x) (ha r).symm)
  have hqs : Submodule.span (X.p.obj t₀) (Set.range q) = ⊤ :=
    top_unique (m₀.span_range_root ▸ Submodule.span_mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨j x, hqj x⟩))
  -- the pairing
  let _ : Module (X.p.obj t) N₀ := Module.compHom N₀ σ
  let _ : Module (X.p.obj t) (L.module t₀) := Module.compHom (L.module t₀) σ
  let b : N ⊗[X.p.obj t] N →ₗ[X.p.obj t] L.module t₀ :=
    TensorProduct.lift (LinearMap.mk₂ (X.p.obj t) (fun x y => sq₀ (q x) (q y))
      (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
      (fun r x y => by rw [hq, LinearMap.map_smul₂]; rfl)
      (fun x y y' => by rw [map_add, map_add])
      (fun r x y => by rw [hq, map_smul]; rfl))
  obtain ⟨g, hg, hgb⟩ := exists_semilinear_lift (χ := RingHom.id (X.p.obj t)) (σ := σ) hp
    (L.map_smul p) (L.span_range_map p) b.toAddMonoidHom fun r z => b.map_smul r z
  have hb : Function.Surjective b := fun z => by
    obtain ⟨z, rfl⟩ := hs₀ z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | tmul x y =>
      obtain ⟨x, rfl⟩ := surjective_of_span_range hp hq hqs x
      obtain ⟨y, rfl⟩ := surjective_of_span_range hp hq hqs y
      exact ⟨x ⊗ₜ y, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
  let g' : N ⊗[X.p.obj t] N →ₗ[X.p.obj t] L.module t := { g with map_smul' := hg }
  have hg' : Function.Surjective g' := by
    refine LinearMap.range_eq_top.1 (top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := RingHom.ker σ) Module.Finite.fg_top ?_ fun z _ => ?_))
    · exact fun x hx => Ideal.radical_le_jacobson ⟨2, (pow_two x).trans (hz x x hx hx)⟩
    · obtain ⟨x, hx⟩ := hb (L.map p z)
      have h : L.map p (z - g x) = 0 := by
        rw [map_sub, hgb, sub_eq_zero]
        exact hx.symm
      exact Submodule.mem_sup.2 ⟨g' x, ⟨x, rfl⟩, z - g x,
        mem_ker_smul_top hp (L.map_smul p) (L.span_range_map p) h, add_sub_cancel _ _⟩
  let Q : SquareRootPoint L := ⟨t, .of _ N, inferInstanceAs (Module.Invertible _ (_ ⊗[_] _)),
    TensorProduct.curry g', by
      have h : TensorProduct.lift (TensorProduct.curry g') = g' := TensorProduct.ext' fun _ _ => rfl
      rwa [h]⟩
  let p' : Q ⟶ (⟨t₀, N₀, hN₀, sq₀, hs₀⟩ : SquareRootPoint L) :=
    { point := p
      root := q
      root_smul := hq
      span_range_root := hqs
      map_square := fun x y => hgb (x ⊗ₜ y) }
  obtain ⟨u, hu⟩ := hw p' hp hz m₀
  exact ⟨u.point, congrArg Hom.point hu⟩

end LanglandsStatement

end
