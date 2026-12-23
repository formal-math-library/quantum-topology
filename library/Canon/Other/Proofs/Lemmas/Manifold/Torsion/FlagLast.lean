import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlocksByLast
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces

/-!
# The flags that end in a set, read by their last faces

The flags of a simplicial complex that end in a set of faces, twisted through their last faces,
are the barycentric subdivision relative to the other faces. They are acyclic with the complex of
that set twisted by the same weights and have its torsion up to sign.

## Main results

* `Canon.EndingFlag.exists_sign_torsion_last`: the comparison of torsions.
-/

noncomputable section

open Finsupp
open Canon.BasedChainComplex (IsSquareZero IsCocycle twist ofFaces faceEquiv)

namespace Canon

/-- The sign of reversing the order of `k + 1` places. -/
def reversalSign (k : ℕ) : ℤˣ :=
  ∏ i ∈ Finset.range (k + 1), (-1) ^ i

theorem reversalSign_succ (k : ℕ) : reversalSign (k + 1) = reversalSign k * (-1) ^ (k + 1) :=
  Finset.prod_range_succ _ _

namespace EndingFlag

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {face : ι → Finset V} {dim : ι → ℕ} {m : ℕ}
  {d : ι → ι → ℤ} {q : ι → Prop} [Fintype (Subtype q)] {F : Type} [Field F] [CharZero F]
  {w : ι → ι → Fˣ}

/-- **Subdivision relative to the other faces.** The flags ending in a set `q` of faces of a
simplicial complex, twisted through their last faces, have up to sign the torsion of the complex
of `q` twisted by the same weights. -/
theorem exists_sign_torsion_last (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s T, T ⊆ face s → T.Nonempty → ∃ t, face t = T) (hm : ∀ s, dim s ≤ m)
    (hfacet : ∀ r s, d r s ≠ 0 → face r ⊆ face s ∧ dim s = dim r + 1)
    (hunit : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s * d r s = 1)
    (hmul : ∀ r s, ∑ t, d r t * d t s = 0)
    (haug : ∀ s, ∑ r, d r s * (if dim r = 0 then 1 else 0) = 0)
    (hw : ∀ r, w r r = 1)
    (hC : IsSquareZero (fun s : Subtype q => dim s) fun r s => (twist d w r s : F))
    (hD : IsSquareZero (deg : EndingFlag (fun r s => face r ⊂ face s) q m → ℕ)
      (twist incidence fun r s => w r.last s.last : _ → _ → F)) :
    ((ofFaces _ _ hC).IsAcyclic ↔ (ofFaces _ _ hD).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (h : (ofFaces _ _ hC).IsAcyclic) (h' : (ofFaces _ _ hD).IsAcyclic),
        h'.torsion = ((ε : ℤ) : F) * h.torsion := by
  classical
  -- signs that list the flags from their last faces
  let ζ : EndingFlag (fun r s => face r ⊂ face s) q m → Fˣ := fun f =>
    Units.map (Int.castRingHom F).toMonoidHom (reversalSign f.deg)
  have hζ : ∀ f, (ζ f : F) = ((reversalSign f.deg : ℤ) : F) := fun f => rfl
  have hsq : ∀ f, (ζ f : F) * ζ f = 1 := fun f => by
    rw [← Units.val_mul, ← map_mul, Int.units_mul_self, map_one, Units.val_one]
  let a' : EndingFlag (fun r s => face r ⊂ face s) q m → _ → F := fun r s =>
    (ζ r : F) * twist incidence (fun r s => w r.last s.last) r s * ζ s
  have hD' : IsSquareZero deg a' := fun r s h => by
    have h0 : ∀ t, a' r t * a' t s = (ζ r : F) * ζ s *
        (twist incidence (fun r s => w r.last s.last) r t *
          twist incidence (fun r s => w r.last s.last) t s) := fun t => by
      simp only [a']
      linear_combination (ζ r : F) * ζ s * twist incidence (fun r s => w r.last s.last) r t *
        twist incidence (fun r s => w r.last s.last) t s * hsq t
    rw [Finset.sum_congr rfl fun t _ => h0 t, ← Finset.mul_sum, hD r s h, mul_zero]
  let e k := faceEquiv (deg : EndingFlag (fun r s => face r ⊂ face s) q m → ℕ) k
  let flag k (l : Fin ((ofFaces _ _ hD').rank k)) : Fin (k + 1) → ι :=
    (e k l).1.seq (e k l).2 ∘ Fin.rev
  have hdiff : ∀ k l x, (ofFaces _ _ hD').differential k l x =
      flagBoundary (fun b a => (w a b : F)) k (single (flag (k + 1) x) 1) (flag k l) :=
    fun k l x => by
    have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
    have h1 : deg (faceEquiv deg k l).1 = k := (faceEquiv deg k l).2
    have h2 : deg (faceEquiv deg (k + 1) x).1 = k + 1 := (faceEquiv deg (k + 1) x).2
    have hsign : ((reversalSign k : ℤ) : F) * ((reversalSign (k + 1) : ℤ) : F) * (-1) ^ (k + 1) =
        1 := by
      rw [← Int.cast_mul, ← Units.val_mul, reversalSign_succ, ← mul_assoc, Int.units_mul_self,
        one_mul]
      push_cast
      rw [← pow_add, Even.neg_one_pow ⟨k + 1, rfl⟩]
    show (ζ (faceEquiv deg k l).1 : F) *
      twist incidence (fun r s => w r.last s.last) (faceEquiv deg k l).1
        (faceEquiv deg (k + 1) x).1 * ζ (faceEquiv deg (k + 1) x).1 = _
    rw [twist_incidence_last hw (fun r => ssubset_irrefl (face r)) h1 h2, hζ, hζ, h1, h2]
    linear_combination flagBoundary (fun b a => (w a b : F)) k
      (single (flag (k + 1) x) 1) (flag k l) * hsign
  have hflag : ∀ k, Function.Injective (flag k) := fun k l l' h => by
    exact (e k).injective (Subtype.ext (ext_seq _ _
      (Fin.rev_surjective.injective_comp_right h)))
  have hfirst : ∀ k l, q (flag k l 0) := fun k l => by
    show q ((e k l).1.seq (e k l).2 (Fin.rev 0))
    rw [Fin.rev_zero, seq_last]
    exact (e k l).1.mem_last
  have hchain : ∀ k l, IsFlagFor (fun r s => face s ⊂ face r) (flag k l) := fun k l j => by
    show face ((e k l).1.seq (e k l).2 j.succ.rev) ⊂ face ((e k l).1.seq (e k l).2 j.castSucc.rev)
    rw [Fin.rev_succ, Fin.rev_castSucc]
    exact (e k l).1.isFlagFor_seq (e k l).2 j.rev
  have hmem : ∀ k (f : Fin (k + 1) → ι), q (f 0) → IsFlagFor (fun r s => face s ⊂ face r) f →
      f ∈ Set.range (flag k) := fun k f hf hc => by
    have hE := isExactAbove_subfaces hinj hcard hdown hm hfacet hunit hmul haug
    have hk := hE.deg_add_le hc
    obtain ⟨r, hr, hseq⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s) (q := q) (m := m)
      (f := f ∘ Fin.rev) (k := k) (Nat.le_of_add_left_le hk)
      (fun j => by
        simp only [Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc]
        exact hc j.rev)
      (by simpa using hf)
    obtain ⟨l, hl⟩ := (e k).surjective ⟨r, hr⟩
    refine ⟨l, ?_⟩
    show (e k l).1.seq (e k l).2 ∘ Fin.rev = f
    have key : ∀ x : {y : EndingFlag (fun r s => face r ⊂ face s) q m // y.deg = k},
        x.1 = r → x.1.seq x.2 = r.seq hr := by
      rintro ⟨x, _⟩ rfl
      rfl
    rw [key _ (by rw [hl]), hseq]
    exact funext fun i => by simp [Fin.rev_rev]
  obtain ⟨ε, hε⟩ := BasedChainComplex.exists_sign_torsion_eq_of_flags_by_last (u := w) (p := q)
    hinj hcard hdown hm hfacet hunit hmul haug hC hdiff hflag hfirst hchain hmem
  obtain ⟨hiff, htor⟩ := hε F (RingHom.id F)
  obtain ⟨hiff', ε', hε'⟩ := BasedChainComplex.exists_sign_torsion_ofFaces hD' hD
    (Equiv.refl _) (fun _ => rfl) ζ (fun r s _ => by
      simp only [Equiv.refl_apply, a']
      linear_combination -(twist incidence (fun r s => w r.last s.last) r s * ζ s) * hsq r)
  refine ⟨hiff.symm.trans hiff', ε' * (∏ f : EndingFlag (fun r s => face r ⊂ face s) q m,
      reversalSign (deg f) ^ ((-1 : ℤ) ^ (deg f + 1))) * ε,
    fun h h' => ?_⟩
  have hDa : (ofFaces deg a' hD').IsAcyclic := hiff.2 h
  have e1 : hDa.torsion = ((ε : ℤ) : F) * h.torsion := htor hDa h
  rw [hε' hDa h', e1]
  have hprod : ∏ f, (ζ f : F) ^ ((-1 : ℤ) ^ (deg f + 1)) =
      (((∏ f : EndingFlag (fun r s => face r ⊂ face s) q m,
        reversalSign (deg f) ^ ((-1 : ℤ) ^ (deg f + 1)) : ℤˣ) : ℤ) : F) := by
    change _ = ((Units.map (Int.castRingHom F).toMonoidHom _ : Fˣ) : F)
    rw [map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun f _ => by
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rw [hprod]
  simp only [Units.val_mul, Int.cast_mul]
  ring

end EndingFlag

end Canon
