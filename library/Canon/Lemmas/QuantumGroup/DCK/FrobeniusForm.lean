/-
The specialised form with the torus of a lattice is a symmetric algebra over its l-centre.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeLeading
import Canon.Lemmas.QuantumGroup.DCK.SymmetricForm

/-!
# The specialised form is a symmetric algebra over its `l`-centre

At a primitive `l`-th root of unity the specialised form of a lattice datum is free over the span
of the monomials with all exponents and the torus part divisible by `l`.  The coordinate of the
monomial in which all root vectors have the exponent `l - 1` is a perfect form, and a trace.

## Main result

* `Uq.latticeSpecialization.exists_symmetricForm`: the form, after any base change.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

variable (Λ C) in
/-- The height and the exponents of the root vectors of an index, in a linearly ordered group. -/
private def rootOrd (w : List I) : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+
    ℤ ×ₗ Lex (Fin w.length → ℤ) ×ₗ Lex (Fin w.length → ℤ) where
  toFun p := toLex (height (C.wordWeight w p.1) + height (C.wordWeight w p.2.2),
    toLex (toLex (fun r => (p.1 r : ℤ)), toLex fun r => (p.2.2 r : ℤ)))
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, Pi.zero_apply, Nat.cast_zero]
    rfl
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_add, map_add]
    rw [add_add_add_comm]
    rfl

private theorem rootOrd_nonneg {w : List I} (hw : C.IsReducedWord w)
    (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) : 0 ≤ rootOrd Λ C w p := by
  have h (a : Fin w.length → ℕ) : 0 ≤ height (C.wordWeight w a) := height_nonneg (by
    rw [CartanDatum.wordWeight_apply]
    exact Finset.sum_nonneg fun r _ => nsmul_nonneg
      (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) _)
  exact Prod.Lex.toLex_mono ⟨add_nonneg (h p.1) (h p.2.2), Prod.Lex.toLex_mono
    ⟨Pi.toLex_monotone fun r => Int.natCast_nonneg _, Pi.toLex_monotone fun r =>
      Int.natCast_nonneg _⟩⟩

private theorem rootOrd_lt_of_isDckLower {w : List I}
    {c p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
    (h : IsDckLower C w (c.1, 0, c.2.2) (p.1, 0, p.2.2)) : rootOrd Λ C w c < rootOrd Λ C w p := by
  have hcast {n : ℕ} {a a' : Fin n → ℕ} (h : toLex a < toLex a') :
      toLex (fun r => (a r : ℤ)) < toLex fun r => (a' r : ℤ) := by
    obtain ⟨r, h1, h2⟩ := h
    exact ⟨r, fun s hs => show (a s : ℤ) = a' s by exact_mod_cast h1 s hs,
      show (a r : ℤ) < a' r by exact_mod_cast h2⟩
  simp only [rootOrd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl (hcast h2)⟩
  · exact Or.inr ⟨h1, Or.inr ⟨by rw [show c.1 = p.1 from h2], hcast h3⟩⟩

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ}
  {w : List I} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)

namespace latticeSpecialization

include hl hodd hd hζ in
/-- **The specialised form is a symmetric algebra** over its `l`-centre `Z`, also after a base
change to `S`. -/
theorem exists_symmetricForm [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hR : Function.Injective (rootSum R)) {Z : Type*} [CommRing Z]
    [Algebra Z (latticeSpecialization k R ζ)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization k R ζ)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p)))
    (S : Type*) [CommRing S] [Algebra Z S] :
    ∃ τ : S ⊗[Z] latticeSpecialization k R ζ →ₗ[S] S, (∀ x y, τ (x * y) = τ (y * x)) ∧
      ∀ f : S ⊗[Z] latticeSpecialization k R ζ →ₗ[S] S, ∃! c, ∀ x, f x = τ (x * c) := by
  classical
  have : NeZero l := ⟨by omega⟩
  let β := Module.Free.chooseBasis ℤ Λ
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := R) hC hg hw hR
  have hlat := isCentralLattice_monomial hC hl hodd hd hζ hg hw β hR b hb
  have hZ'' (x) : x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ hlat.latticeHom.range := by
    rw [hZ', ← hb, ← hlat.range_latticeHom, Subalgebra.mem_toSubmodule]
  have hκ (g : (Fin w.length → ZMod l) × (_ → ZMod l) × (Fin w.length → ZMod l)) :
      latticeRep β l w g + (fun r => l - 1 - (g.1 r).val,
        -β.equivFun.symm fun j => ((g.2.1 j).val : ℤ), fun r => l - 1 - (g.2.2 r).val) =
      latticeRep β l w (-1, 0, -1) := by
    have h1 (n : ZMod l) : n.val + (l - 1 - n.val) = (-1 : ZMod l).val := by
      have h2 : ((l - 1 : ℕ) : ZMod l) = -1 := by
        rw [Nat.cast_sub hl.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_one_lt (by omega))]
      have := n.val_lt
      omega
    refine Prod.ext (funext fun r => h1 _) (Prod.ext ?_ (funext fun r => h1 _))
    simp [latticeRep]
  obtain ⟨e, y, he, h⟩ := hlat.exists_dual hZ hZ'' (rootOrd_nonneg (Λ := Λ) hw.1)
    (c := fun p p' => ((ζ ^ R.monomialTwist w p p' : kˣ) : k)) (fun _ _ => Units.ne_zero _)
    (fun p p' => by
      rw [hb]
      exact Submodule.span_mono (Set.image_mono fun r hr => rootOrd_lt_of_isDckLower hr)
        (monomial_mul_sub_mem hC hg hw p p')) hκ
  obtain ⟨τ, hτ, hf⟩ := Algebra.exists_form_baseChange e h S
  exact ⟨τ, Algebra.form_mul_comm_baseChange
    (coord_mul_comm hC hg hw β hζ hb hlat hZ'' he) hτ, hf⟩

end latticeSpecialization

end Uq

end QuantumGroup
