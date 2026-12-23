/-
The link of a vertex of the second surface in the sense of the orientation of the manifold.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkSweep

/-!
# The fan of the second surface, backwards

The weights of the tetrahedra at a vertex are the negative weights of their positively ordered
corners.  With these corners the link of a vertex of the second surface off the first is the
disc inside the closed route that runs around the fan backwards.

## Main results

* `exists_isDiscLink_target_reverse`: the link with positive corners.
-/

open CategoryTheory PreAbstractSimplicialComplex TuraevViro Function

noncomputable section

namespace ShortProofs.TuraevViroExtended

namespace Route

variable {U : Type}

/-- A dart can be appended to a route. -/
theorem exists_route_snoc : ∀ {p a : U} (γ : Route U p a) (b : U),
    ∃ γ' : Route U p b, γ'.darts = γ.darts ++ [(a, b)]
  | _, _, nil u, b => ⟨cons u (nil b), rfl⟩
  | _, _, cons v γ, b => by
    obtain ⟨γ', h⟩ := exists_route_snoc γ b
    exact ⟨cons v γ', by simp [darts, h]⟩

/-- A route can be run backwards. -/
theorem exists_route_reverse : ∀ {p a : U} (γ : Route U p a),
    ∃ γ' : Route U a p, γ'.darts = (γ.darts.map Prod.swap).reverse
  | _, _, nil u => ⟨nil u, rfl⟩
  | _, _, cons (u := u) v γ => by
    obtain ⟨γ', h⟩ := exists_route_reverse γ
    obtain ⟨γ'', h'⟩ := exists_route_snoc γ' v
    exact ⟨γ'', by simp [darts, h', h]⟩

end Route

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) {p : Fin m} {T : Type*} {corners : T → Fin 3 → Fin m}
  {R : Finset T} (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)

include W hinj in
/-- **The link at a vertex of the second surface off the first**, with positive corners, is a
disc bounded by the closed route that runs backwards around the fan. -/
theorem exists_isDiscLink_target_reverse {d₀ : K'.Dart} (hp : W.target d₀.1.1 = p)
    (hoff : p ∉ Set.range W.source)
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z}) :
    ∃ γ : Route (Fin m) (W.target d₀.1.2) (W.target d₀.1.2),
      γ.darts = ((fanSides S' W.target d₀ (minimalPeriod (⇑S'.rot) d₀)).map Prod.swap).reverse ∧
      IsDiscLink corners R γ (Route.nil _) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_route_fanSides (S := S') (f := W.target) d₀
  obtain ⟨γ, hγ⟩ := γ₀.exists_route_reverse
  rw [hγ₀] at hγ
  have hdisc : ∀ d j, d.1.1 = d₀.1.1 → S'.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨e, -, h1, -⟩ := W.exists_side_source
      ((StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).2 hdf)
    exact hoff ⟨_, h1.trans ((congrArg W.target hd).trans hp)⟩
  have hmem : ∀ x y, (x, y) ∈ γ.darts ↔
      (y, x) ∈ fanSides S' W.target d₀ (minimalPeriod (⇑S'.rot) d₀) := fun x y => by
    rw [hγ, List.mem_reverse, List.mem_map]
    refine ⟨fun ⟨d, hd, he⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact hd
  refine ⟨γ, hγ, isDiscLink_of_link W.isOrientation W.isManifold hpos hinj hall (fun x y => ?_)
    ?_ (List.nodup_singleton _) ?_⟩
  · rw [hmem, mem_fanSides_iff hdisc, free_linkSide_iff W]
    simp only [Route.darts, List.not_mem_nil, or_false]
    rw [or_iff_right (fun ⟨d, _, h, _⟩ => hoff ⟨_, h⟩)]
    exact exists_congr fun d => and_congr_right fun _ => and_congr
      ⟨fun h => by rw [h, hp], fun h => W.target_strictMono.injective (h.trans hp.symm)⟩ and_comm
  · rw [hγ]
    simpa [Route.darts] using
      (nodup_fanSides S' _ W.target_strictMono.injective d₀ le_rfl).map Prod.swap_injective
  · rw [hγ]
    have := minimalPeriod_rot_pos S' d₀
    simp [fanSides]
    omega

end ShortProofs.TuraevViroExtended
