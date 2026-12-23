import Canon.Lemmas.Supplements.WebsterWilliamson.AdicFlatSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerTorsion

/-!
# The torsion elements of divisible groups

## Main result

* `Supplements.WebsterWilliamson.isAdicFlat_of_powerTorsion`: the elements of divisible groups
  that the powers of `ℓ` kill form an adic system of flat modules.
-/

open CategoryTheory Limits Opposite WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

universe w v u

/-- Let the sections of the `m`-th sheaf of a projective system be the elements of a divisible group
that `ℓ ^ m` kills, and let the transition maps be the multiplication by `ℓ`. The system is an adic
system of flat modules. -/
theorem isAdicFlat_of_powerTorsion {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Type w} [CommRing R] [HasSheafify J (ModuleCat.{w} R)] {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {M : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{w} R)} {A : C → Type*} [∀ p, AddCommGroup (A p)]
    (hA : ∀ p (N : ℕ), N ≠ 0 → ∀ a : A p, ∃ b, N • b = a)
    (e : ∀ p (m : ℕ), (M.obj (op m)).obj.obj (op p) ≃+ PowerTorsion ℓ m (A p))
    (he : ∀ p (m : ℕ) x, (e p m ((M.map (homOfLE m.le_succ).op).hom.app (op p) x)).val =
      ℓ • (e p (m + 1) x).val) : IsAdicFlat ℓ M := by
  have key (p : C) (m : ℕ) (x : (M.obj (op (m + 1))).obj.obj (op p))
      (hx : ℓ • (e p (m + 1) x).val = 0) : ∃ y, ℓ ^ m • y = x := by
    obtain ⟨y, hy⟩ := hA p _ (pow_ne_zero m hℓ) (e p (m + 1) x).val
    refine ⟨(e p _).symm (.mk y (by rw [pow_succ', mul_smul, hy, hx])), (e p _).injective
      (PowerTorsion.ext ?_)⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_nsmul, PowerTorsion.val_mk, hy]
  refine isAdicFlat_iff.2 fun m ↦ ⟨epi_of_locally fun p y ↦ ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun q f _ ↦ ?_⟩, ⟨?_, exact_of_locally _ fun p x hx ↦ ⟨⊤, GrothendieckTopology.top_mem _ _,
      fun q f _ ↦ ?_⟩⟩, ⟨?_, exact_of_locally _ fun p x hx ↦ ⟨⊤, GrothendieckTopology.top_mem _ _,
        fun q f _ ↦ ?_⟩⟩⟩
  · let y' := e q m ((M.obj (op m)).obj.map f.op y)
    obtain ⟨a, ha⟩ := hA q ℓ hℓ y'.val
    refine ⟨(e q (m + 1)).symm (.mk a (by rw [pow_succ, mul_smul, ha, y'.pow_smul_val])),
      (e q m).injective (PowerTorsion.ext ?_)⟩
    rw [he, AddEquiv.apply_symm_apply, PowerTorsion.val_mk, ha]
  · ext p x
    refine (e p.unop m).injective (PowerTorsion.ext ((he p.unop m (ℓ ^ m • x)).trans ?_))
    rw [map_nsmul, map_nsmul, smul_smul, ← pow_succ', PowerTorsion.pow_smul_val]
    exact (congrArg PowerTorsion.val (map_zero (e p.unop m))).symm
  · have h : (M.map (homOfLE m.le_succ).op).hom.app (op q)
        ((M.obj (op (m + 1))).obj.map f.op x) = 0 :=
      (ConcreteCategory.congr_hom ((M.map (homOfLE m.le_succ).op).hom.naturality f.op) x).trans
        ((congrArg ((M.obj (op m)).obj.map f.op) hx).trans (map_zero _))
    exact key q m _ (by rw [← he, h, map_zero, map_zero])
  · ext p x
    refine (e p.unop (m + 1)).injective (PowerTorsion.ext ?_)
    change (e p.unop (m + 1) (ℓ • ℓ ^ m • x)).val = _
    rw [smul_smul, ← pow_succ', map_nsmul, PowerTorsion.pow_smul]
    exact (congrArg PowerTorsion.val (map_zero (e p.unop (m + 1)))).symm
  · have h : ℓ • (M.obj (op (m + 1))).obj.map f.op x = 0 :=
      (map_nsmul ((M.obj (op (m + 1))).obj.map f.op).hom ℓ x).symm.trans
        ((congrArg ((M.obj (op (m + 1))).obj.map f.op) hx).trans (map_zero _))
    exact key q m _ (by rw [← map_nsmul, ← map_nsmul, h, map_zero, map_zero])

end Supplements.WebsterWilliamson
