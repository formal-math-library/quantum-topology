/-
A system whose regions form one orbit lies in a polygonal system with one face.
-/
import Canon.Lemmas.StableMappingClass.Chord.Connected
import Canon.Lemmas.StableMappingClass.Chord.Moves

/-!
# Systems with one face

When the regions of a system `S` form one orbit, the arcs outside `S` between different faces of
a polygonal system containing `S` can be removed one after another until one face is left.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S E : Set (Sym2 P)}

/-- With two faces or more there is a chord outside `S` between two different faces. -/
theorem exists_between_faces (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hE : IsPolygonal H Q E) (hSE : S ⊆ E)
    (horb : ∀ R R', IsRegion Q S R → IsRegion Q S R' → ∃ g ∈ H, (g • ·) '' R = R')
    (h : 2 ≤ faceCount H Q E) :
    ∃ x y, s(x, y) ∈ E ∧ s(x, y) ∉ S ∧ IsCorner Q E (x, y) ∧ IsCorner Q E (y, x) ∧
      ∀ g ∈ H, ¬Relation.ReflTransGen (Turn E) (x, y) (g • y, g • x) := by
  have hA := hQ.toIsActing
  let F : {c : P × P // IsCorner Q E c} → Quot (FaceStep H Q E) := fun c =>
    Quot.mk _ (Quot.mk _ c)
  have hturn : ∀ c d : {c : P × P // IsCorner Q E c}, Turn E c.1 d.1 → F c = F d :=
    fun c d ht => Quot.sound ⟨c, d, rfl, rfl, ht⟩
  have hsmul : ∀ c d : {c : P × P // IsCorner Q E c}, CornerRel H Q E c d → F c = F d :=
    fun c d hcd => congrArg (Quot.mk _) (Quot.sound hcd)
  have hwalk : ∀ (c : {c : P × P // IsCorner Q E c}) {d : P × P},
      Relation.ReflTransGen (Turn E) c.1 d → ∃ hd : IsCorner Q E d, F c = F ⟨d, hd⟩ := by
    intro c d hd
    induction hd with
    | refl => exact ⟨c.2, rfl⟩
    | tail _ ht ih =>
      obtain ⟨he, hF⟩ := ih
      exact ⟨ht.isCorner hE.toIsSystem, hF.trans (hturn ⟨_, he⟩ ⟨_, _⟩ ht)⟩
  obtain ⟨c, d, hcS, hdc, hne⟩ : ∃ c d : {c : P × P // IsCorner Q E c},
      s(c.1.1, c.1.2) ∉ S ∧ d.1 = (c.1.2, c.1.1) ∧ F c ≠ F d := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ c d, F c = F d := rel_of_singleOrbit hQ hS hE hSE (Setoid.ker F) hturn hcon
      hsmul horb
    have : Subsingleton (Quot (FaceStep H Q E)) := ⟨fun p q => by
      induction p using Quot.ind with
      | mk p => induction q using Quot.ind with
        | mk q => induction p using Quot.ind with
          | mk c => induction q using Quot.ind with
            | mk d => exact hall c d⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    rw [faceCount] at h
    omega
  obtain ⟨⟨x, y⟩, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  subst hdc
  refine ⟨x, y, hc.1, hcS, hc, hd, fun g hg hpath => hne ?_⟩
  obtain ⟨hgd, hF⟩ := hwalk ⟨(x, y), hc⟩ hpath
  exact hF.trans (hsmul ⟨_, hd⟩ ⟨_, hgd⟩ ⟨g, hg, rfl⟩).symm

/-- A system whose regions form one orbit lies in a polygonal system with at most one face, with
the same difference of faces and arcs. -/
theorem exists_faceCount_le_one (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hE : IsPolygonal H Q E) (hSE : S ⊆ E)
    (horb : ∀ R R', IsRegion Q S R → IsRegion Q S R' → ∃ g ∈ H, (g • ·) '' R = R') :
    ∃ E', IsPolygonal H Q E' ∧ S ⊆ E' ∧ faceCount H Q E' ≤ 1 ∧
      arcCount H Q E' + faceCount H Q E = arcCount H Q E + faceCount H Q E' := by
  obtain ⟨n, hn⟩ : ∃ n, faceCount H Q E = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    by_cases h2 : faceCount H Q E ≤ 1
    · exact ⟨E, hE, hSE, h2, rfl⟩
    obtain ⟨x, y, hxy, hxyS, hcx, hcy, hsides⟩ :=
      exists_between_faces hQ hS hE hSE horb (by omega)
    have hxQ := hE.mem x y hxy
    have hyQ := hE.mem_right hxy
    let E₀ : Set (Sym2 P) := {c ∈ E | ∀ g ∈ H, translate g s(x, y) ≠ c}
    have hE₀ : IsSystem H Q E₀ :=
      { mem := fun u v h => hE.mem u v h.1
        ne := fun u v h => hE.ne u v h.1
        not_crosses := fun c hc d hd => hE.not_crosses c hc.1 d hd.1
        translate_mem := fun g hg c hc => ⟨hE.translate_mem g hg c hc.1, fun k hk e =>
          hc.2 (g⁻¹ * k) (H.mul_mem (H.inv_mem hg) hk)
            (by rw [translate_mul, e, translate_inv_translate])⟩
        finite_orbits := hE.finite_orbits.imp fun F hF c hc => hF c hc.1 }
    have hins : insertChord H E₀ s(x, y) = E := by
      ext c
      refine ⟨?_, fun hc => ?_⟩
      · rintro (h | ⟨g, hg, rfl⟩)
        exacts [h.1, hE.translate_mem g hg _ hxy]
      · by_cases h : ∀ g ∈ H, translate g s(x, y) ≠ c
        · exact Or.inl ⟨hc, h⟩
        · push Not at h
          exact Or.inr h
    have hne := hE.ne x y hxy
    have hes : IsEssential Q s(x, y) := by
      intro u v e
      have key : ∀ a b, IsCorner Q E (a, b) → s(a, b) = s(x, y) →
          ∃ z ∈ Q, Between a z b := by
        intro a b hab he
        by_contra hcon
        push Not at hcon
        exact hab.2 ⟨hE.mem a b hab.1, hE.mem_right hab.1, hE.ne a b hab.1, hcon⟩
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [key _ _ hcx rfl, key _ _ hcy Sym2.eq_swap]
    have hnot : s(x, y) ∉ E₀ := fun h => h.2 1 H.one_mem (translate_one _)
    have hE₀' : IsPolygonal H Q E₀ := IsPolygonal.of_insertChord hQ.toIsActing hE₀ hxQ hyQ hes
      (hins.symm ▸ hE) (hins.symm ▸ hsides)
    have hcount := faceCount_insertChord hQ hE₀' hxQ hyQ hne
      (fun c hc => hE.not_crosses c hc.1 _ hxy) hnot hes
    rw [hins] at hcount
    have hSE₀ : S ⊆ E₀ := fun c hc => ⟨hSE hc, fun g hg e => hxyS (by
      have := hS.translate_mem g⁻¹ (H.inv_mem hg) c hc
      rwa [← e, translate_inv_translate] at this)⟩
    obtain ⟨E', h1, h3, h4, h5⟩ := ih _ (by omega) hE₀' hSE₀ rfl
    exact ⟨E', h1, h3, h4, by omega⟩

end StableMappingClass.Chord
