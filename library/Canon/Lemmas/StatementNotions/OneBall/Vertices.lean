/-
The vertices of the simplicial monoid of embeddings of the unit interval.
-/
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Embeddings of the unit interval

An embedding of the unit interval in itself is the same as a homeomorphism to an interval in it.

## Main results

* `PLBlob.existsUnique_equiv_embeddings`
-/

open Set Simplicial

namespace PLBlob

/-- The vertices of the simplicial monoid of embeddings that fix the points of `T` are the
homeomorphisms, which fix these points, of the unit interval to the intervals that it contains. -/
theorem existsUnique_equiv_embeddings (T : Set (Icc (0 : ℝ) 1)) :
    ∃! e : (embeddings T) _⦋0⦌ ≃
        {f : (J : {J : OneBall // J.carrier ⊆ Icc 0 1}) × (OneBall.unit ⟶ J.1) //
          ∀ x ∈ T, (f.2.1 x : ℝ) = x},
      ∀ φ p (x : Icc (0 : ℝ) 1), (φ.1 p x : ℝ) = (e φ).1.2.1 x := by
  choose ψ hψ using fun f : {f : (J : {J : OneBall // J.carrier ⊆ Icc 0 1}) ×
      (OneBall.unit ⟶ J.1) // ∀ x ∈ T, (f.2.1 x : ℝ) = x} =>
    exists_embedding f.1.1.1.2 (f.1.1.2 f.1.1.1.first.2).1 (f.1.1.2 f.1.1.1.last.2).2 f.1.2 f.2
  have hext {φ φ' : (embeddings T) _⦋0⦌} (h : ∀ p x, (φ.1 p x : ℝ) = φ'.1 p x) : φ = φ' :=
    Subtype.ext (funext fun p => funext fun x => Subtype.ext (h p x))
  let p₀ : stdSimplex ℝ (Fin (0 + 1)) := default
  have hinj : Function.Injective ψ := by
    intro f g h
    have hfg x : (f.1.2.1 x : ℝ) = g.1.2.1 x :=
      (hψ f p₀ x).symm.trans ((congrArg (fun φ => (φ.1 p₀ x : ℝ)) h).trans (hψ g p₀ x))
    obtain ⟨⟨⟨J, hJ⟩, f⟩, hf⟩ := f
    obtain ⟨⟨⟨J', hJ'⟩, g⟩, hg⟩ := g
    obtain rfl : J = J' := OneBall.eq_of_forall_eq hfg
    obtain rfl : f = g := OneBall.hom_ext fun x => Subtype.ext (hfg x)
    rfl
  have hsurj : Function.Surjective ψ := fun φ => by
    have hm : StrictMono (φ.1 p₀) := φ.2.2.1 p₀
    obtain ⟨g, hg⟩ := OneBall.exists_hom zero_lt_one (hm zero_lt_one)
      (fun x => ⟨φ.1 p₀ x, hm.monotone x.2.1, hm.monotone x.2.2⟩)
      ((isPL_iff_val fun _ => rfl).1 (IsPLFamily.isPL φ.2.1 p₀)) (fun _ _ h => hm h) rfl rfl
    exact ⟨⟨⟨⟨_, Icc_subset_Icc (φ.1 p₀ 0).2.1 (φ.1 p₀ 1).2.2⟩, g⟩, fun x hx =>
      (congrArg Subtype.val (hg x)).trans (congrArg Subtype.val (φ.2.2.2 p₀ x hx))⟩, hext fun p x =>
        (hψ _ p x).trans ((congrArg Subtype.val (hg x)).trans
          (congrArg (fun p => (φ.1 p x : ℝ)) (Subsingleton.elim p₀ p)))⟩
  have he φ : ψ ((Equiv.ofBijective ψ ⟨hinj, hsurj⟩).symm φ) = φ :=
    Equiv.ofBijective_apply_symm_apply _ _ φ
  exact ⟨(Equiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun φ p x =>
    (congrArg (fun φ => (φ.1 p x : ℝ)) (he φ)).symm.trans (hψ _ p x), fun e h =>
      Equiv.ext fun φ => hinj ((hext fun p x => (hψ _ p x).trans (h φ p x).symm).trans (he φ).symm)⟩

end PLBlob
