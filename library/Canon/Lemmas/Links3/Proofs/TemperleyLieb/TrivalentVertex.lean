/-
The two versions of the trivalent vertices of Temperley–Lieb recoupling theory.
-/
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Vertex
import Canon.Published3.TemperleyLieb.TrivalentVertex

/-!
# Trivalent vertices, twice

The proofs define a trivalent vertex for given numbers `x`, `y`, `z` of strands between its legs.
The official vertex is defined for three colours, which determine these numbers.

## Main results

* `Published3.Links.TemperleyLieb.toMatching_triad`: the diagrams in the middle agree.
* `Published3.Links.TemperleyLieb.homEquiv_vertex`, `homEquiv_covertex`: the vertices agree.
-/

noncomputable section

open CategoryTheory TemperleyLiebB

namespace Published3.Links.TemperleyLieb

variable {a b c : ℕ} (x y z : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c)

/-- **The diagram in the middle of a vertex**: `x` strands join the legs `a` and `c`, `y` strands
join `a` and `b`, and `z` strands join `b` and `c`. -/
theorem toMatching_triad :
    Diagram.toMatching (Recoupling.triad y x z ((Nat.add_comm y x).trans ha) hb hc) =
      Canon.PlanarMatching.vertexMatching x y z ha hb hc := by
  subst ha hb hc
  refine Canon.PlanarMatching.ext (funext fun p => ?_)
  have hn : x + 0 + z = x + z := by omega
  have hm : x + (y + y) + z = x + y + (y + z) := by omega
  obtain ⟨w, rfl⟩ := ((Canon.PlanarMatching.tensorEquiv (x + 0) (x + (y + y)) z z).trans
    (Equiv.sumCongr (finCongr hn) (finCongr hm))).surjective p
  refine Eq.trans ?_ (Canon.PlanarMatching.cast_partner hn hm
    (((Canon.PlanarMatching.id x).tensor (Canon.PlanarMatching.nestedCup y)).tensor
      (Canon.PlanarMatching.id z)) (Canon.PlanarMatching.tensorEquiv _ _ _ _ w)).symm
  rw [Canon.PlanarMatching.tensor_partner]
  change Recoupling.triadPartner y x z ((Nat.add_comm y x).trans rfl) rfl rfl _ = _
  rcases w with w | (w | w)
  · obtain ⟨v, rfl⟩ := (Canon.PlanarMatching.tensorEquiv x x 0 (y + y)).surjective w
    rw [Sum.map_inl, Canon.PlanarMatching.tensor_partner]
    rcases v with (v | v) | (v | v)
    · exact if_pos v.2
    · exact dif_pos v.2
    · exact v.elim0
    · have h := v.2
      change (if h : x + (v : ℕ) < x then _ else if h' : x + (v : ℕ) < x + 2 * y then _ else _) = _
      rw [dif_neg (by omega), dif_pos (by omega)]
      refine congrArg Sum.inr (Fin.ext ?_)
      change 2 * x + 2 * y - 1 - (x + (v : ℕ)) = x + (y + y - (v + 1))
      omega
  · refine (if_neg (Nat.not_lt.2 (Nat.le_add_right x w))).trans (congrArg Sum.inr (Fin.ext ?_))
    change x + (w : ℕ) + 2 * y = x + (y + y) + w
    omega
  · change (if h : x + (y + y) + (w : ℕ) < x then _ else
      if h' : x + (y + y) + (w : ℕ) < x + 2 * y then _ else _) = _
    rw [dif_neg (by omega), dif_neg (by omega)]
    refine congrArg Sum.inl (Fin.ext ?_)
    change x + (y + y) + (w : ℕ) - 2 * y = x + w
    omega

universe u

variable {k : Type u} [CommRing k] (δ : k)

include ha hb hc in
/-- The official vertex for legs that are joined by `x`, `y` and `z` strands. -/
private theorem vertex_eq :
    Recoupling.vertex k δ a b c =
      (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) ≫
        (Finsupp.single (Recoupling.triad y x z ((Nat.add_comm y x).trans ha) hb hc) 1 :
          TLCat.obj k δ c ⟶ TLCat.obj k δ (a + b)) ≫
        tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) := by
  have h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] := by
    refine ⟨fun r => ?_, fun r => ?_, x + y + z, ?_⟩
    · fin_cases r <;> simp
    · fin_cases r <;> simp <;> omega
    · simp
      omega
  have hy : (a + b - c) / 2 = y := by omega
  have hx : (a + c - b) / 2 = x := by omega
  have hz : (b + c - a) / 2 = z := by omega
  rw [Recoupling.vertex, dif_pos h]
  simp only [hx, hy, hz]

/-- The Jones–Wenzl elements of two legs side by side. -/
private theorem homEquiv_tensorHom_jonesWenzl :
    homEquiv δ (a + b) (a + b) (tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b)) =
      Canon.TL.tensorHom δ (Canon.TL.jonesWenzl δ a).asHom (Canon.TL.jonesWenzl δ b).asHom :=
  (homEquiv_tensorLin δ _ _).trans (congrArg₂ (Canon.TL.tensorHom δ) (homEquiv_jonesWenzl δ a)
    (homEquiv_jonesWenzl δ b))

/-- The reflection in a horizontal line fixes the Jones–Wenzl elements of two legs side by side. -/
private theorem flipLin_tensorHom_jonesWenzl :
    flipLin (tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) : Diagram (a + b) (a + b) →₀ k) =
      tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) := by
  have key (x : Diagram a a →₀ k) (y : Diagram b b →₀ k) :
      flipLin (tensorLin x y) = tensorLin (flipLin x) (flipLin y) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
    | single d r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
      | single e r' =>
        rw [tensorLin_single_single, flipLin_single, flipLin_single, flipLin_single,
          tensorLin_single_single, Diagram.flip_tensor]
  exact (key _ _).trans (congrArg₂ (fun x y => tensorLin x y) (flip_jonesWenzl δ a)
    (flip_jonesWenzl δ b))

/-- **The trivalent vertices agree**: for legs that are joined by `x`, `y` and `z` strands the
official vertex with one leg below goes to that of the proofs. -/
theorem homEquiv_vertex :
    homEquiv δ c (a + b) (Recoupling.vertex k δ a b c) = Canon.TL.vertexUp δ x y z ha hb hc := by
  rw [vertex_eq x y z ha hb hc δ]
  exact (homEquiv_comp δ _ _).trans (congrArg₂ (· ≫ ·) (homEquiv_jonesWenzl δ c)
    ((homEquiv_comp δ _ _).trans (congrArg₂ (· ≫ ·) ((homEquiv_diagram δ _).trans
      (congrArg _ (toMatching_triad x y z ha hb hc))) (homEquiv_tensorHom_jonesWenzl δ))))

/-- **The reflected vertices agree**: for legs that are joined by `x`, `y` and `z` strands the
official vertex with one leg above goes to that of the proofs. -/
theorem homEquiv_covertex :
    homEquiv δ (a + b) c (Recoupling.covertex k δ a b c) =
      Canon.TL.vertexDown δ x y z ha hb hc := by
  have h : Recoupling.covertex k δ a b c =
      (tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) :
          TLCat.obj k δ (a + b) ⟶ TLCat.obj k δ (a + b)) ≫
        (Finsupp.single (Recoupling.triad y x z ((Nat.add_comm y x).trans ha) hb hc).flip 1 :
          TLCat.obj k δ (a + b) ⟶ TLCat.obj k δ c) ≫
        (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) := by
    have key (f : Diagram c c →₀ k) (D : Diagram c (a + b)) (g : Diagram (a + b) (a + b) →₀ k) :
        flipLin (compose δ f (compose δ (Finsupp.single D 1) g)) =
          compose δ (flipLin g) (compose δ (Finsupp.single D.flip 1) (flipLin f)) := by
      rw [flipLin_compose, flipLin_compose, flipLin_single, compose_assoc]
    refine (congrArg flipLin (vertex_eq x y z ha hb hc δ)).trans ((key _ _ _).trans ?_)
    exact congrArg₂ (fun g f => compose δ g (compose δ (Finsupp.single _ 1) f))
      (flipLin_tensorHom_jonesWenzl δ) (flip_jonesWenzl δ c)
  rw [h]
  exact (homEquiv_comp δ _ _).trans (congrArg₂ (· ≫ ·) (homEquiv_tensorHom_jonesWenzl δ)
    ((homEquiv_comp δ _ _).trans (congrArg₂ (· ≫ ·) ((homEquiv_diagram δ _).trans
      (congrArg _ (congrArg Canon.PlanarMatching.reflect (toMatching_triad x y z ha hb hc))))
      (homEquiv_jonesWenzl δ c))))

end Published3.Links.TemperleyLieb
