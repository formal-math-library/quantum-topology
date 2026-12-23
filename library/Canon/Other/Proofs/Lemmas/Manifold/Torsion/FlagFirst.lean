import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagDuality
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces

/-!
# The flags that start in a set, read by their first faces

When the incidences of the faces are exact above each face, the flags that start in an upward
closed set, twisted through their first faces, are acyclic with the complex of that set twisted by
the same weights, and have its torsion up to sign.

## Main results

* `Canon.EndingFlag.exists_sign_torsion_first`
-/

noncomputable section

open Finsupp
open Canon.BasedChainComplex (IsSquareZero IsCocycle IsFlagDual twist ofFaces faceEquiv)

namespace Canon.EndingFlag

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} {dim : ι → ℕ} {m : ℕ} {d : ι → ι → ℤ}
  {o : ι → ℤ} {p q : ι → Prop} [Fintype (Subtype p)] {F : Type} [Field F] [CharZero F]
  {w : ι → ι → Fˣ}

/-- The flags in a set upward closed in `q` that start in it, twisted through their first faces,
have up to sign the torsion of the complex of that set twisted by the same weights. -/
theorem exists_sign_torsion_first (hE : IsExactAbove lt dim m d o)
    (hp : ∀ {r s}, p r → lt r s → p s) (hpq : ∀ r, p r → q r)
    [Fintype {f : EndingFlag lt q m // p f.first}] (hw : ∀ r, w r r = 1) (hodd : Odd m)
    (hC : IsSquareZero (fun s : Subtype p => dim s) fun r s => (twist d w r s : F))
    (hD : IsSquareZero (fun f : {f : EndingFlag lt q m // p f.first} => f.1.deg)
      fun r s => (twist incidence (fun r s => w s.first r.first) r.1 s.1 : F)) :
    ((ofFaces _ _ hC).IsAcyclic ↔ (ofFaces _ _ hD).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (h : (ofFaces _ _ hC).IsAcyclic) (h' : (ofFaces _ _ hD).IsAcyclic),
        h'.torsion = ((ε : ℤ) : F) * h.torsion := by
  have : IsTrans ι lt := ⟨fun _ _ _ => hE.trans⟩
  have hirr : ∀ r, ¬lt r r := fun r h => lt_irrefl _ (hE.deg_lt h)
  let e k := faceEquiv (fun f : {f : EndingFlag lt q m // p f.first} => f.1.deg) k
  let flag k (l : Fin ((ofFaces _ _ hD).rank k)) : Fin (k + 1) → ι := (e k l).1.1.seq (e k l).2
  have hF : IsFlagDual dim p m (RingHom.id F) flag d o w :=
    IsFlagDual.of_isExactAbove hE (fun k l x => ?_) (fun k l l' h => ?_) (fun k l => ?_)
      (fun k l => (e k l).1.1.isFlagFor_seq (e k l).2) fun k f hf hflag => ?_
  · obtain ⟨ε, hε⟩ := hF.exists_sign_torsion_eq (hd := hC) hodd
    obtain ⟨h₁, h₂, h₃⟩ := hε F (RingHom.id F) (RingHom.id F) rfl
    exact ⟨⟨h₁, h₂ rfl⟩, ε, fun h h' => h₃ h h'⟩
  · exact twist_incidence_first hw hirr (e k l).2 (e (k + 1) x).2
  · exact (e k).injective (Subtype.ext (Subtype.ext (ext_seq _ _ h)))
  · show p ((e k l).1.1.seq (e k l).2 0)
    rw [seq_zero]
    exact (e k l).1.2
  · have hlast : p (f (Fin.last k)) :=
      (eq_or_lt_of_le (isFlagFor_iff_liftFun.1 hflag) (Fin.zero_le _)).elim (· ▸ hf) (hp hf)
    obtain ⟨r, hr, rfl⟩ := exists_seq_eq (lt := lt)
      (Nat.le_of_add_left_le (hE.deg_add_le hflag)) hflag (hpq _ hlast)
    obtain ⟨l, hl⟩ := (e k).surjective ⟨⟨r, r.seq_zero hr ▸ hf⟩, hr⟩
    have key : ∀ (x : {y : {f : EndingFlag lt q m // p f.first} // y.1.deg = k}),
        x.1.1 = r → x.1.1.seq x.2 = r.seq hr := by
      rintro ⟨⟨x, _⟩, _⟩ rfl
      rfl
    exact ⟨l, key _ (by rw [hl])⟩

end Canon.EndingFlag
