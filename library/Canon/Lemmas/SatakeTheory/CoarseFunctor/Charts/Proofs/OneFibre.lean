import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartPushforward

/-!
# Crystals that are seen at one point

Let a crystal on a prestack be seen at one point: maps out of it are zero if they are zero after a
map to its restriction to the chart of the point. Then it is zero on charts that do not meet the
point. On a chart that meets the point in a delta object, the crystal is a retract of this object,
provided that the automorphisms of the point act on the crystal by scalars. So endomorphisms of the
crystal are scalars if those of the delta object are.

## Main results

* `SatakeTheory.MainEquivalence.isZero_toChart_of_subsingleton`: charts that do not meet the point.
* `SatakeTheory.MainEquivalence.nonempty_retract`: charts that meet it.
* `SatakeTheory.MainEquivalence.exists_eq_smul_id`: endomorphisms.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {b w d : X.obj}

/-- An automorphism of a point that acts on the fibre of a crystal by a scalar. -/
def ActsByScalar (β : b ⟶ b) (Y : StableHomotopy (isStableCategory_qcoh X.deRham)) : Prop :=
  ∃ (ν : 𝟭 (ChartCrystal b) ≅ chartPull β) (a : k), ν.hom.app ((toChart b).obj Y) =
    a • eqToHom (Functor.congr_obj (toChart_chartPull β).symm Y)

variable (hw : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : w ⟶ c),
    (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : w ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {m : b ⟶ d} {n : w ⟶ d}
  (hd : ∀ {y : X.obj} (f : b ⟶ y) (g : w ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {T : ChartCrystal b} {Y : StableHomotopy (isStableCategory_qcoh X.deRham)}
  (ε : T ⟶ (toChart b).obj Y)
  (hε : ∀ {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (φ : Y ⟶ F),
    ε ≫ (toChart b).map φ = 0 → φ = 0)

include hw hd hε

/-- **Maps on a chart** are read on its coproduct with the point. -/
theorem eq_zero_of_comp_chartPull_eq_zero {C : ChartCrystal w} (q : (toChart w).obj Y ⟶ C)
    (hq : (chartPull m).map ε ≫ eqToHom (Functor.congr_obj
      ((toChart_chartPull m).trans (toChart_chartPull n).symm) Y) ≫ (chartPull n).map q = 0) :
    q = 0 := by
  obtain ⟨G, ε', h₁, h₂⟩ := exists_chartPushforward hw (x := b) (c := d) (n := n) (m := m)
    (fun f g => (hd g f).imp fun t ht => ⟨ht.1.symm, fun s hs => ht.2 s hs.symm⟩) C
  obtain ⟨φ, hφ⟩ := (h₁ Y).2 q
  have h : φ = 0 := hε φ ((h₂ T).1 (by
    have e := Functor.congr_hom ((toChart_chartPull m).trans (toChart_chartPull n).symm) φ
    simp only [Functor.comp_map] at e
    simp only [Functor.map_comp, e, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Functor.map_zero, Limits.zero_comp]
    rw [← hq, ← hφ]
    simp only [Functor.map_comp]))
  rw [← hφ, h]
  simp only [Functor.map_zero, Limits.zero_comp]

/-- The crystal is zero on charts that do not meet the point. -/
theorem isZero_toChart_of_subsingleton [Subsingleton (X.p.obj d)] :
    Limits.IsZero ((toChart w).obj Y) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 (eq_zero_of_comp_chartPull_eq_zero hw hd ε hε _
    (Limits.IsZero.eq_of_tgt (isZero_chartPull_of_forall n fun s p => ?_) _ _))
  exact (p.2.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one (X.p.map s).hom, Subsingleton.elim (1 : X.p.obj d) 0, map_zero]
    exact zero_mem _))).elim

section Delta

variable {g : w ⟶ b} {δ : ChartCrystal w} (e : T ⟶ (chartPull g).obj δ)
  (he : ∀ {V : ChartCrystal w} (f : T ⟶ (chartPull g).obj V),
    ∃ f' : δ ⟶ V, e ≫ (chartPull g).map f' = f)
  (hT : ∀ {V : ChartCrystal w} (ξ : (chartPull m).obj T ⟶ (chartPull n).obj V),
    (∀ (s : d ⟶ b) (β : b ⟶ b), m ≫ s = 𝟙 b → n ≫ s = g ≫ β → ActsByScalar β Y →
      (chartPull s).map ξ = 0) → ξ = 0)

include he hT

/-- **On a chart that meets the point** the crystal is a retract of the delta object. -/
theorem nonempty_retract : Nonempty (Retract ((toChart w).obj Y) δ) := by
  let j : (toChart b).obj Y ⟶ (chartPull g).obj ((toChart w).obj Y) :=
    eqToHom (Functor.congr_obj (toChart_chartPull g).symm Y)
  obtain ⟨r, hr⟩ := he (ε ≫ j)
  obtain ⟨C, q, _, hC⟩ := Pretriangulated.distinguished_cocone_triangle r
  have hrq : r ≫ q = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hC
  have hq : q = 0 := by
    refine eq_zero_of_comp_chartPull_eq_zero hw hd ε hε q (hT _ fun s β hs hβ ⟨ν, a, hν⟩ => ?_)
    have h₁ : ε ≫ j ≫ (chartPull g).map q = 0 := by
      rw [← Category.assoc, ← hr, Category.assoc, ← Functor.map_comp, hrq, Functor.map_zero,
        Limits.comp_zero]
    have h₂ : ε ≫ eqToHom (Functor.congr_obj (toChart_chartPull β).symm Y) ≫
        (chartPull β).map (j ≫ (chartPull g).map q) = 0 := by
      have h := ν.hom.naturality (j ≫ (chartPull g).map q)
      rw [hν, Linear.smul_comp, Functor.id_map] at h
      have h' := congrArg (ε ≫ ·) h
      simp only [Linear.comp_smul] at h'
      rw [← Category.assoc, h₁, Limits.zero_comp, eq_comm] at h'
      refine (smul_eq_zero.1 h').elim (fun ha => ?_) id
      have h₀ : 𝟙 ((toChart b).obj Y) = 0 := by
        have := ν.hom_inv_id_app ((toChart b).obj Y)
        rw [hν, ha, zero_smul, Limits.zero_comp] at this
        exact this.symm
      rw [← Category.comp_id ε, h₀, Limits.comp_zero, Limits.zero_comp]
    have e₁ := Functor.congr_hom ((chartPull_chartPull m s).trans ((congrArg chartPull hs).trans
      (chartPull_id b))) ε
    have e₂ := Functor.congr_hom ((chartPull_chartPull n s).trans ((congrArg chartPull hβ).trans
      (chartPull_chartPull g β).symm)) q
    simp only [Functor.comp_map, Functor.id_map] at e₁ e₂
    simp only [Functor.map_comp, eqToHom_map, e₁, e₂, Category.assoc, eqToHom_trans_assoc, j]
      at h₂ ⊢
    rw [reassoc_of% h₂, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨i, hi⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hC (𝟙 _) (by
    exact (congrArg (𝟙 _ ≫ ·) hq).trans Limits.comp_zero)
  exact ⟨⟨i, r, hi.symm⟩⟩

/-- **Endomorphisms of the crystal** are scalars if those of the delta object are. -/
theorem exists_eq_smul_id (hδ : ∀ f : δ ⟶ δ, ∃ a : k, f = a • 𝟙 δ) (f : Y ⟶ Y) :
    ∃ a : k, f = a • 𝟙 Y := by
  obtain ⟨r⟩ := nonempty_retract hw hd ε hε e he hT
  obtain ⟨a, ha⟩ := hδ (r.r ≫ (toChart w).map f ≫ r.i)
  have h : (toChart w).map (f - a • 𝟙 Y) = 0 := by
    have h := congrArg (fun x => r.i ≫ x ≫ r.r) ha
    simp only [Category.assoc, r.retract, r.retract_assoc, Category.comp_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp] at h
    rw [Functor.map_sub, Functor.map_smul, (toChart w).map_id, h, sub_self]
  refine ⟨a, sub_eq_zero.1 (hε _ ?_)⟩
  have h' := Functor.congr_hom (toChart_chartPull g).symm (f - a • 𝟙 Y)
  rw [h', Functor.comp_map, h, Functor.map_zero]
  simp only [Limits.comp_zero, Limits.zero_comp]

/-- Maps from the crystal to a shift of it are zero if those of the delta object are. -/
theorem eq_zero_of_hom_shift {i : ℤ} (hδ : ∀ f : δ ⟶ δ⟦i⟧, f = 0) (f : Y ⟶ Y⟦i⟧) : f = 0 := by
  obtain ⟨r⟩ := nonempty_retract hw hd ε hε e he hT
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (deRhamMap (elementsProj X (coyoneda.obj (Opposite.op w)))))
  have h₀ := hδ (r.r ≫ (toChart w).map f ≫ ((toChart w).commShiftIso i).hom.app Y ≫ r.i⟦i⟧' )
  have h : (toChart w).map f = 0 := by
    have h := congrArg (fun x => r.i ≫ x ≫ r.r⟦i⟧' ) h₀
    simp only [Category.assoc, r.retract_assoc, ← Functor.map_comp, r.retract, Limits.comp_zero,
      Limits.zero_comp] at h
    exact Limits.zero_of_comp_mono _ h
  refine hε _ ?_
  have h' := Functor.congr_hom (toChart_chartPull g).symm f
  rw [h', Functor.comp_map, h, Functor.map_zero]
  simp only [Limits.comp_zero, Limits.zero_comp]

end Delta

end SatakeTheory.MainEquivalence

end
