/-
The values of A2 webs by the rules for the elliptic faces.
-/
import Canon.Lemmas.Skein.Spider.A2.WebBasis
import Canon.Lemmas.WebCategory.Invariants

/-!
# Kuperberg's definition of the A2 spider

The web space `W(s)` of a sign string is the space of formal combinations of the non-elliptic webs
with these ends.  Every other web has a value in it, by induction: a loop is `[3]`, a bigon `-[2]`
times a strand, a square the sum of the two pairings of its legs.  In the spider by generators and
relations the morphisms out of the empty string are `W(s)`, and the morphism of a web is its value.

## Main results

* `Skein.A2.web_induction`: every web arises from non-elliptic ones by isotopy and elliptic faces.
* `Skein.A2.exists_linearEquiv_webSpace_iff`: the spider has the web spaces of the source.
-/

noncomputable section

namespace Skein.A2

open CategoryTheory MonoidalCategory PresentedBicategory PlanarWebSignature QuantumGroup

variable {s : List signature.Colour}

/-- A list of layers on a word has one word on top. -/
theorem isWeb_right_unique {x y y' : List signature.Colour} {d : List signature.Layer}
    (h : signature.IsWeb x y d) (h' : signature.IsWeb x y' d) : y = y' := by
  induction d generalizing x with
  | nil => exact (isDiag_nil_iff.1 h).symm.trans (isDiag_nil_iff.1 h')
  | cons l d ih => exact ih h.2.2.2 h'.2.2.2

/-- The word between two parts of a web. -/
theorem exists_isWeb_of_append {x z : List signature.Colour} {d e : List signature.Layer}
    (h : signature.IsWeb x z (d ++ e)) : ∃ y, signature.IsWeb x y d ∧ signature.IsWeb y z e := by
  induction d generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons l d ih =>
    obtain ⟨y, h₁, h₂⟩ := ih h.2.2.2
    exact ⟨y, ⟨h.1, h.2.1, h.2.2.1, h₁⟩, h₂⟩

/-- The words around a slab of a web. -/
theorem isWeb_around {x y l r : List signature.Colour} {a b w : List signature.Layer}
    (hw : signature.IsWeb x y w) (hne : w ≠ [])
    (h : signature.IsWeb [] s (a ++ whiskLayers l r w ++ b)) :
    signature.IsWeb [] (l ++ x ++ r) a ∧ signature.IsWeb (l ++ y ++ r) s b := by
  obtain ⟨m', h', hb⟩ := exists_isWeb_of_append h
  obtain ⟨m, ha, hm⟩ := exists_isWeb_of_append h'
  have hx : m = l ++ x ++ r := by
    obtain ⟨p, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h₁ := (isDiag_cons_iff.1 hm).2.2.1
    rw [h₁, (isDiag_cons_iff.1 hw).2.2.1]
    simp
  subst hx
  exact ⟨ha, isWeb_right_unique hm (hw.whisk l r) ▸ hb⟩

/-- The two planar pairings of the legs of a square. -/
theorem isWeb_pairings (e : ℤˣ) :
    signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e, -e], .cup e, [])] ∧
      signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e], .cup (-e), [-e])] := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    exact ⟨by repeat' constructor, by repeat' constructor⟩

/-- The vertices among the pieces of a web. -/
theorem vertices_strip (d : List signature.Layer) :
    A2Layers.vertices (A2Layers.strip d) = vertexCount d := by
  simp only [A2Layers.vertices, A2Layers.strip, vertexCount, List.map_map]
  congr 2
  funext ⟨l, p, r⟩
  cases p <;> rfl

/-- A property of webs that is kept by isotopy holds for every web when it holds for the
non-elliptic ones and for a web with an elliptic face if it holds for the webs without this face. -/
theorem web_induction {P : signature.Web [] s → Prop}
    (iso : ∀ d d', Isotopic d d' → P d' → P d) (basis : ∀ d, IsNonElliptic (.mk _ d) → P d)
    (loop : ∀ (a b : List signature.Layer) (l r : List signature.Colour) (e : ℤˣ) h h',
      P ⟨a ++ b, h'⟩ → P ⟨a ++ whiskLayers l r (loopLayers e) ++ b, h⟩)
    (bigon : ∀ (a b : List signature.Layer) (l r : List signature.Colour) (e : ℤˣ) h h',
      P ⟨a ++ b, h'⟩ → P ⟨a ++ whiskLayers l r (bigonLayers e) ++ b, h⟩)
    (square : ∀ (a b : List signature.Layer) (l r : List signature.Colour) (e : ℤˣ) h h₁ h₂,
      P ⟨a ++ whiskLayers l r [([], .cup e, []), ([e, -e], .cup e, [])] ++ b, h₁⟩ →
      P ⟨a ++ whiskLayers l r [([], .cup e, []), ([e], .cup (-e), [-e])] ++ b, h₂⟩ →
      P ⟨a ++ whiskLayers l r (squareLayers e) ++ b, h⟩) (d : signature.Web [] s) : P d := by
  induction hn : vertexCount d.1 using Nat.strong_induction_on generalizing d with
  | _ n ih =>
  have eq {d d' : signature.Web [] s} (h : d.1 = d'.1) (h' : P d') : P d := Subtype.ext h ▸ h'
  have hl := A2Layers.exec_strip d.2
  obtain ⟨l', hi, hc⟩ := A2Layers.good_of_exec hl
  have key : ∀ {x y : List A2Layers.Layer}, A2Layers.Erase [] x y →
      ∀ (hx : A2Layers.exec (A2Layers.ups []) x = some (A2Layers.ups s))
        (hy : A2Layers.exec (A2Layers.ups []) y = some (A2Layers.ups s)),
      P (A2Layers.webOf y hy) → P (A2Layers.webOf x hx) := by
    intro x y h
    induction h with
    | iso h => exact fun hx hy => iso _ _ (A2Layers.isotopic_webOf (s := []) h hx hy)
    | trans h₁ _ ih₁ ih₂ => exact fun hx hy h => ih₁ hx (h₁.exec_eq.symm.trans hx) (ih₂ _ hy h)
    | @erase u v p x q hp =>
      intro hx hy h
      have hp' : A2Layers.exec [] p = some (u ++ [] ++ v) := by simpa using hp
      have e₀ := A2Layers.dress_strip (loopLayers_isWeb (A2Layers.signOf x))
      rw [A2Layers.strip_loopLayers, A2Layers.upOf_signOf] at e₀
      have e₁ : A2Layers.dress [] (p ++ A2Layers.shift u.length (A2Layers.loopWeb x) ++ q) =
          A2Layers.dress [] p ++ whiskLayers (A2Layers.signs u) (A2Layers.signs v)
            (loopLayers (A2Layers.signOf x)) ++ A2Layers.dress (u ++ v) q := by
        rw [List.append_assoc, A2Layers.dress_append hp',
          A2Layers.dress_append (A2Layers.exec_shift (A2Layers.exec_loopWeb x) u v),
          A2Layers.dress_shift (A2Layers.exec_loopWeb x), ← List.append_assoc, List.append_nil, ← e₀]
        rfl
      have e₂ : A2Layers.dress [] (p ++ q) = A2Layers.dress [] p ++ A2Layers.dress (u ++ v) q :=
        A2Layers.dress_append hp q
      exact eq (d' := ⟨_, e₁ ▸ (A2Layers.webOf _ hx).2⟩) e₁ (loop _ _ _ _ _ _
        (e₂ ▸ (A2Layers.webOf _ hy).2) (eq e₂.symm h))
  have hl' : A2Layers.exec [] l' = some (A2Layers.ups s) := hi.exec_eq.symm.trans hl
  have h₀ := key hi hl hl'
  rw [A2Layers.webOf_strip] at h₀
  refine h₀ ?_
  set d' : signature.Web [] s := A2Layers.webOf l' hl'
  have hs' : A2Layers.strip d'.1 = l' := A2Layers.strip_dress hl'
  have hv : vertexCount d'.1 = n := by
    rw [← hn, ← vertices_strip, ← vertices_strip, hs', hi.vertices_eq]
  rcases hc with hr | ⟨π, hπ⟩
  · obtain ⟨e, h | h⟩ := A2Layers.exists_contains_of_reducible (d := d') (hs'.symm ▸ hr)
    · obtain ⟨l, r, a, b, w, ha, hb, e', hi'⟩ := h
      refine iso _ _ hi' (eq (d' := ⟨_, e' ▸ w.2⟩) e'
        (bigon a b l r e _ (ha.append hb) (ih _ ?_ _ rfl)))
      rw [← hv, hi'.vertexCount_eq, e']
      simp [vertexCount, whiskLayers, A2.bigon, bigonLayers, Piece.vertexNumber]
      omega
    · obtain ⟨l, r, a, b, w, ha, hb, e', hi'⟩ := h
      refine iso _ _ hi' (eq (d' := ⟨_, e' ▸ w.2⟩) e' (square a b l r e _
        ((ha.append ((isWeb_pairings e).1.whisk l r)).append hb)
        ((ha.append ((isWeb_pairings e).2.whisk l r)).append hb) (ih _ ?_ _ rfl) (ih _ ?_ _ rfl))) <;>
      · rw [← hv, hi'.vertexCount_eq, e']
        simp [vertexCount, whiskLayers, A2.square, squareLayers, Piece.vertexNumber]
        omega
  · exact basis _ ((A2Layers.isNonElliptic_iff _).2 ⟨π, l', hπ, by rw [hs']; exact .refl _ _⟩)

variable {K : Type*} [CommRing K] (v : Kˣ)

/-- A slab of a web may be replaced by what the relations make of it. -/
theorem diagEq_slab {x y : List signature.Colour} {w : List signature.Layer}
    {m : signature.Diagram K}
    (h : PlanarWebCategory.DiagEq (relations v) x y (layerProd K w) m) {a b : List signature.Layer}
    {l r : List signature.Colour} (ha : signature.IsWeb [] (l ++ x ++ r) a)
    (hb : signature.IsWeb (l ++ y ++ r) s b) :
    PlanarWebCategory.DiagEq (relations v) [] s (layerProd K (a ++ whiskLayers l r w ++ b))
      (layerProd K a * whisk K l r m * layerProd K b) := by
  have h' : PlanarWebCategory.DiagEq (relations v) [] s
      (layerProd K a * whisk K l r (layerProd K w) * layerProd K b)
      (layerProd K a * whisk K l r m * layerProd K b) :=
    ((PlanarWebCategory.DiagEq.refl (prod_mem_cells ha)).mul (h.whisk l r)).mul
      (.refl (prod_mem_cells hb))
  convert h' using 1
  simp [layerProd, whiskLayers, whisk_prod, mul_assoc, Function.comp_def]

/-- A loop in a web of the spider is a factor `[3]`. -/
theorem ofWebClass_loop {a b : List signature.Layer} {l r : List signature.Colour} {e : ℤˣ}
    (h h') :
    (PlanarWebCategory.ofWebClass (.mk _ ⟨a ++ whiskLayers l r (loopLayers e) ++ b, h⟩) :
      𝟙_ (Spider v) ⟶ ⟨s⟩) = qInt v 3 • PlanarWebCategory.ofWebClass (.mk _ ⟨a ++ b, h'⟩) := by
  obtain ⟨ha, hb⟩ := isWeb_around (loopLayers_isWeb e) (by simp [loopLayers]) h
  have hd := diagEq_slab v (PlanarWebCategory.diagEq_of_rel (Relation.loop e)
    (prod_mem_cells (loopLayers_isWeb e)) (Submodule.smul_mem _ _ (one_mem_cells () _))) ha hb
  refine hd.mk_eq.trans ((Hom₂.mk_congr ?_).trans (Hom₂.mk_smul _ _))
  simp [layerProd]

/-- A bigon in a web of the spider is a factor `-[2]`. -/
theorem ofWebClass_bigon {a b : List signature.Layer} {l r : List signature.Colour} {e : ℤˣ}
    (h h') :
    (PlanarWebCategory.ofWebClass (.mk _ ⟨a ++ whiskLayers l r (bigonLayers e) ++ b, h⟩) :
      𝟙_ (Spider v) ⟶ ⟨s⟩) = -qInt v 2 • PlanarWebCategory.ofWebClass (.mk _ ⟨a ++ b, h'⟩) := by
  obtain ⟨ha, hb⟩ := isWeb_around (bigonLayers_isWeb e) (by simp [bigonLayers]) h
  have hd := diagEq_slab v (m := (-qInt v 2) • 1) (PlanarWebCategory.diagEq_of_rel
    (by simpa [relations] using Relation.bigon (v := v) e)
    (prod_mem_cells (bigonLayers_isWeb e)) (Submodule.smul_mem _ _ (one_mem_cells () _))) ha hb
  refine hd.mk_eq.trans ((Hom₂.mk_congr ?_).trans (Hom₂.mk_smul _ _))
  simp [layerProd]

/-- A square in a web of the spider is the sum of its two resolutions. -/
theorem ofWebClass_square {a b : List signature.Layer} {l r : List signature.Colour} {e : ℤˣ}
    (h h₁ h₂) :
    (PlanarWebCategory.ofWebClass (.mk _ ⟨a ++ whiskLayers l r (squareLayers e) ++ b, h⟩) :
      𝟙_ (Spider v) ⟶ ⟨s⟩) = PlanarWebCategory.ofWebClass (.mk _
        ⟨a ++ whiskLayers l r [([], .cup e, []), ([e, -e], .cup e, [])] ++ b, h₁⟩) +
      PlanarWebCategory.ofWebClass (.mk _
        ⟨a ++ whiskLayers l r [([], .cup e, []), ([e], .cup (-e), [-e])] ++ b, h₂⟩) := by
  obtain ⟨ha, hb⟩ := isWeb_around (squareLayers_isWeb e) (by simp [squareLayers]) h
  have hd := diagEq_slab v (PlanarWebCategory.diagEq_of_rel
    (m' := layerProd K [([], .cup e, []), ([e, -e], .cup e, [])] +
      layerProd K [([], .cup e, []), ([e], .cup (-e), [-e])])
    (by
      change Relation v _ _ _
      simpa [layerProd, layer, sub_add_eq_sub_sub] using Relation.square (v := v) e)
    (prod_mem_cells (squareLayers_isWeb e)) (add_mem (prod_mem_cells (isWeb_pairings e).1)
      (prod_mem_cells (isWeb_pairings e).2))) ha hb
  refine hd.mk_eq.trans ((Hom₂.mk_congr ?_).trans (Hom₂.mk_add _ _))
  simp [layerProd, whiskLayers, mul_add, add_mul, mul_assoc, whisk_ι]

variable (s)

/-- The A2 spider is Kuperberg's: the morphisms out of the empty string are his web space `W(s)`,
the formal combinations of the non-elliptic webs with ends `s`.  Under this isomorphism webs have
the values that his rules give them, and no others: isotopic webs have one value, a non-elliptic web
is its own value, a loop is a factor `[3]`, a bigon a factor `-[2]`, and a square is the sum of its
two resolutions.  This holds over every commutative ring and for every parameter. -/
theorem exists_linearEquiv_webSpace_iff :
    ∃ φ : ({c : signature.WebClass [] s // IsNonElliptic c} →₀ K) ≃ₗ[K] (𝟙_ (Spider v) ⟶ ⟨s⟩),
      ∀ val : signature.Web [] s → ({c : signature.WebClass [] s // IsNonElliptic c} →₀ K),
        (∀ d, φ (val d) = PlanarWebCategory.ofWebClass (.mk _ d)) ↔
          (∀ d d', Isotopic d d' → val d = val d') ∧
          (∀ d (hd : IsNonElliptic (.mk _ d)), val d = .single ⟨.mk _ d, hd⟩ 1) ∧
          ∀ (a b : List signature.Layer) (l r : List signature.Colour) (e : ℤˣ),
            (∀ h h', val ⟨a ++ whiskLayers l r (loopLayers e) ++ b, h⟩ =
              qInt v 3 • val ⟨a ++ b, h'⟩) ∧
            (∀ h h', val ⟨a ++ whiskLayers l r (bigonLayers e) ++ b, h⟩ =
              -qInt v 2 • val ⟨a ++ b, h'⟩) ∧
            ∀ h h₁ h₂, val ⟨a ++ whiskLayers l r (squareLayers e) ++ b, h⟩ =
              val ⟨a ++ whiskLayers l r [([], .cup e, []), ([e, -e], .cup e, [])] ++ b, h₁⟩ +
              val ⟨a ++ whiskLayers l r [([], .cup e, []), ([e], .cup (-e), [-e])] ++ b, h₂⟩ := by
  obtain ⟨β, hβ⟩ := exists_basis_basisWeb v s
  have hφ c : β.repr.symm (.single c 1) = PlanarWebCategory.ofWebClass c.1 := by
    rw [β.repr_symm_single_one, hβ]
    rfl
  refine ⟨β.repr.symm, fun val => ⟨fun hv => ⟨fun d d' h => ?_, fun d hd => ?_, fun a b l r e =>
    ⟨fun h h' => ?_, fun h h' => ?_, fun h h₁ h₂ => ?_⟩⟩, fun ⟨hi, hb, hr⟩ => web_induction
      (fun d d' h ih => ?_) (fun d hd => ?_) (fun a b l r e h h' ih => ?_)
      (fun a b l r e h h' ih => ?_) (fun a b l r e h h₁ h₂ ih₁ ih₂ => ?_)⟩⟩
  · exact β.repr.symm.injective
      ((hv d).trans ((congrArg _ (Quot.eqvGen_sound h)).trans (hv d').symm))
  · exact β.repr.symm.injective ((hv d).trans (hφ ⟨_, hd⟩).symm)
  · refine β.repr.symm.injective ?_
    rw [map_smul, hv, hv, ofWebClass_loop]
  · refine β.repr.symm.injective ?_
    rw [map_smul, hv, hv, ofWebClass_bigon]
  · refine β.repr.symm.injective ?_
    rw [map_add, hv, hv, hv, ofWebClass_square]
  · exact (congrArg _ (hi d d' h)).trans (ih.trans (congrArg _ (Quot.eqvGen_sound h).symm))
  · exact (congrArg _ (hb d hd)).trans (hφ ⟨_, hd⟩)
  · rw [(hr a b l r e).1 h h', map_smul, ih, ofWebClass_loop]
  · rw [(hr a b l r e).2.1 h h', map_smul, ih, ofWebClass_bigon]
  · rw [(hr a b l r e).2.2 h h₁ h₂, map_add, ih₁, ih₂, ofWebClass_square]

end Skein.A2
